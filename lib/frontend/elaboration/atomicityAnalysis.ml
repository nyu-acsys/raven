open Base
open Ast
open Ast.Stmt
open Ast.Expr
open Util

type au_token = {
  token : Expr.t;
  source_token : Expr.t;
  (* Inputs are frozen before openAU binds its implicit witnesses. *)
  au_input_snapshot : Expr.t;
  au_implicit_snapshot : Expr.t;
  (* Opening identities from all paths, for atomic-block boundary checks. *)
  au_origins : IdentSet.t;
  callable : QualIdent.t;
  callable_args : expr list;
  implicit_bound_vars : expr list;
  (* Where the [openAU] was, so a never-committed update can point back at it. *)
  au_loc : location;
  (* As [inv_updated]/[inv_updated_flag] of [invs], since the [openAU]. *)
  au_updated : bool;
  au_updated_flag : Expr.t;
}

type invs = {
  (* The instance's canonical identity, through aliases; [inv_resource_name] is its
     spelling, which restoration folds back. *)
  inv_name : QualIdent.t;
  inv_resource_name : QualIdent.t;
  inv_args : Expr.t list;
  (* The arguments before [;], which identify the instance. *)
  inv_identity_args : Expr.t list;
  (* Where the [unfold] was, so a never-folded instance can point back at it. *)
  inv_loc : location;
  (* Snapshot of the values of all of the instance's arguments, implicit ones
     included, at the moment it was opened, in a fresh ghost local. The
     matching [fold] must restore exactly these: a local variable in
     [inv_args] can be reassigned in between, and an invariant's implicit
     arguments must never change. *)
  inv_snapshot : Expr.t;
  (* Whether a statement that may make the instance less closable happened since it was
     opened (see [keeps_closable]). Only then, or if the call takes resources, can the
     state on abort of an atomic call fail to close it (see [abort_check]). *)
  inv_updated : bool;
  (* A ghost [Bool] local, false at the [unfold] and set by every such statement, so that
     the check at an atomic call runs only on paths that performed one. *)
  inv_updated_flag : Expr.t;
}

(* A predicate instance folded or unfolded while an atomic update or invariant is open,
   with, for an [unfold], the witnesses that refold it: the variables the [unfold] bound
   its existentials to. *)
type pred_step = {
  pred_kind : Stmt.use_kind;
  pred_quantifier : Stmt.use_quantifier option;
  pred_name : QualIdent.t;
  pred_args : Expr.t list;
  pred_witnesses : (Ident.t * Expr.t) list;
  pred_loc : location;
}

(* The instance [pred] is about, or all of them if it is quantified. *)
let pred_instance (pred : pred_step) : Expr.t =
  let loc = pred.pred_loc in
  Stmt.quantify_use ~loc pred.pred_quantifier
    (Expr.mk_app ~loc ~typ:Type.perm (Expr.Var pred.pred_name) pred.pred_args)

(* The outermost opening of the atomic updates and invariants open: a ghost marker
   assigned there, which the claim of a logically atomic call made while they are open
   replaces (see [abort_check]). *)
type opening = {
  marker : Ident.t;
  opening_loc : location;
  (* The locals written since the opening. *)
  since : IdentSet.t;
}

(* What replaces the marker of an opening claimed by a logically atomic call: giving up
   its ordinary precondition, if [gives_up], and taking the snapshot of the frame its
   aborts must restore. *)
type claim = {
  claimed : Ident.t;
  claim_loc : location;
  gives_up : bool;
  setup : Stmt.t list;
}

type atomicity_check = {
  au_opened : au_token list;
  invs_opened : invs list;
  (* Predicate instances folded or unfolded since an update or instance was opened, most
     recent first, without those an opposite step undid or whose arguments were
     reassigned since. If a call aborts, each step is undone (see [abort_check]). *)
  pred_steps : pred_step list;
  atomic_step_taken : bool;
  (* More than one after branches that each opened. *)
  openings : opening list;
  claims : claim list;
  (* Ordinary posts cannot justify closure at the callee's linearization point.
     A flag is released only after every surrounding AU/invariant is closed. *)
  pending_ordinary_posts : (Ident.t * Stmt.t) list;
  ordinary_post_flags : Ident.t list;
  (* Every marker assigned so far. *)
  markers : Ident.t list;
  mask : Callable.mask;
  (* Certified exact credits and pending grants, distinct from region authority. *)
  exact_mask : Callable.mask;
  (* Immutable input exposure, retaining symbolic predicate dependencies. *)
  exposure : Callable.mask;
  (* Grants not yet certified against [exposure]: exact credits, regions, and regions
     that hold under the separation conditions of their profiles. *)
  exact_candidates : Callable.mask;
  region_candidates : Callable.mask;
  conditional_candidates : NamespaceContract.guarded_grant list;
  (* The cases of the conditional candidates promoted since the last statement, which
     must hold where they are used. *)
  case_obligations : Expr.t list;
  (* Set while analysing the body of a physically atomic block. The block as a
     whole already cost one step in the enclosing context, and no intermediate
     state inside it is observable, so step counting is suspended within.
     Invariant and atomic-update tracking continues, so anything opened inside
     must still be closed inside. *)
  in_atomic_block : bool;
  namespace_draft : NamespaceInference.t;
  separation : NamespaceContract.separation_requirement list;
  callees : QualIdentSet.t;
  (* The masks of the loops this callable enters, cut down to what is available there. *)
  loop_masks : (QualIdent.t * Callable.mask) list;
  scope : QualIdent.t;
  (* The formals the body never writes, which separation instances can mention. *)
  stable_formals : Set.M(Ident).t;
}

type namespace_analysis = {
  callable : Callable.t;
  separation : NamespaceContract.separation_requirement list;
  callees : QualIdentSet.t;
  loop_masks : (QualIdent.t * Callable.mask) list;
}

let project_arguments state ~descendant ~ancestor arguments =
  if QualIdent.equal descendant ancestor then Some arguments
  else
    NamespaceRegions.project_arguments state.namespace_draft.NamespaceInference.regions
      ~descendant ~ancestor arguments

let related state left right =
  Option.is_some (project_arguments state ~descendant:left ~ancestor:right [])
  || Option.is_some (project_arguments state ~descendant:right ~ancestor:left [])

(* Whether [head] is [ancestor] or names one of its descendants. *)
let within_head state head ~ancestor =
  Callable.equal_mask_head head ancestor
  ||
  match (head, ancestor) with
  | Callable.MaskHead.Invariant descendant, Invariant ancestor ->
      Option.is_some (project_arguments state ~descendant ~ancestor [])
  | _ -> false

let complete_grant state (head, args) =
  match head with
  | Callable.MaskHead.Invariant name ->
      Option.exists (NamespaceRegions.declaration state.namespace_draft.regions name)
        ~f:(fun declaration -> List.length args = List.length declaration.formals)
  | Dependencies _ -> true

let grant_credit state ~exact ~regions =
  let exact =
    List.filter exact ~f:(fun ((head, _) as grant) ->
        complete_grant state grant && Callable.is_invariant_head head)
  in
  {
    state with
    exact_candidates = Callable.mask_union state.exact_candidates exact;
    region_candidates =
      Callable.mask_union state.region_candidates
        (List.filter regions ~f:(complete_grant state));
  }

(* An AU token supplies resources, not additional region authority. *)
let check_au_region_authority ~loc ~proc ~formals state arguments =
  let open Rewriter.Syntax in
  let draft = state.namespace_draft in
  if not (NamespaceRegions.has_regions draft.regions) then Rewriter.return ()
  else
    let* required = NamespaceInference.atomic_requirements ~loc proc in
    let+ required = NamespaceInference.normalize_required draft required in
    let required = NamespaceEquations.instantiate formals arguments required in
    List.iter required ~f:(fun ((head, _) as entry) ->
        if
          Callable.is_invariant_head head
          && not (NamespaceRegions.covers_entry draft.regions ~by:state.mask entry)
        then
          Error.type_error loc
            "Opening this atomic update requires input authority for its invariant region")

let compare_separation left right =
  let compare_mask = List.compare Callable.compare_mask_entry in
  match compare_mask left.NamespaceContract.left right.NamespaceContract.left with
  | 0 ->
      begin match compare_mask left.right right.right with
      | 0 ->
          begin match Loc.compare left.loc right.loc with
          | 0 ->
              Option.compare NamespaceContract.compare_separation_instances left.instances
                right.instances
          | order -> order
          end
      | order -> order
      end
  | order -> order

let union_separation left right =
  let canonical requirement =
    if
      List.compare Callable.compare_mask_entry requirement.NamespaceContract.left
        requirement.right
      <= 0
    then requirement
    else
      {
        requirement with
        left = requirement.right;
        right = requirement.left;
        instances =
          Option.map requirement.instances ~f:(fun instances ->
              {
                instances with
                instance_left = instances.instance_right;
                instance_right = instances.instance_left;
              });
      }
  in
  List.map (left @ right) ~f:canonical |> List.dedup_and_sort ~compare:compare_separation

(* The separation conditions under which [grant], with the conditions [extra] of its
   profile, is certified against the input exposure, if it is. *)
let grant_certification ~loc ~exact (draft : NamespaceInference.t)
    (state : atomicity_check) grant extra =
  let open Rewriter.Syntax in
  let* conditions =
    NamespaceEntailment.grant_conditions ~exact ~loc draft.entailment
      ~exposure:state.exposure grant
  in
  let add result requirement =
    match result with
    | None -> Rewriter.return None
    | Some conditions ->
        let* entailed =
          NamespaceEntailment.entails draft.entailment ~assumptions:[] requirement
        in
        if entailed then Rewriter.return (Some conditions)
        else
          let+ impossible =
            NamespaceEntailment.impossible_conditions draft.entailment [ requirement ]
          in
          if impossible then None else Some (requirement :: conditions)
  in
  match conditions with
  | None -> Rewriter.return None
  | Some conditions -> Rewriter.List.fold_left extra ~init:(Some conditions) ~f:add

(* Assertions that the cases of the conditional grants promoted for this statement hold
   here. *)
let case_asserts ~loc (state : atomicity_check) =
  let spec_error =
    [
      Stmt.mk_const_spec_error
        ( Error.Verification Error.Mask,
          loc,
          "An invariant region needed here is granted only in a case that may not hold" );
    ]
  in
  ( { state with case_obligations = [] },
    List.rev_map state.case_obligations ~f:(fun case ->
        Stmt.mk_assert_expr ~loc ~spec_error case) )

(* Certifies the candidates that supply what [required] lacks: exact credits first if
   [exact], then regions. *)
let certify_grants ~loc ~exact required (state : atomicity_check) =
  let open Rewriter.Syntax in
  let draft = state.namespace_draft in
  let supplied state required =
    NamespaceEntailment.covered_regions draft.entailment ~by:state.mask required
    || (exact && NamespaceEntailment.covered ~by:state.exact_mask required)
  in
  let wanted ~exact state grant =
    List.exists required ~f:(fun entry ->
        (not (supplied state [ entry ]))
        &&
        if exact then Callable.equal_mask_head (fst entry) (fst grant)
        else within_head state (fst entry) ~ancestor:(fst grant))
  in
  let promote_candidate ~exact candidates state (grant, extra, cases) =
    if not (wanted ~exact state grant) then Rewriter.return state
    else
      let+ conditions = grant_certification ~loc ~exact draft state grant extra in
      match conditions with
      | None -> state
      | Some conditions ->
          (* The grant needs one of the cases under which it is promised. *)
          let alternatives =
            List.filter_map candidates ~f:(fun (other, _, cases) ->
                Option.some_if (Callable.compare_mask_entry grant other = 0) cases)
          in
          let obligations =
            if List.exists alternatives ~f:List.is_empty then []
            else
              match alternatives with
              | [ _ ] | [] -> cases
              | _ -> [ Expr.mk_or (List.map alternatives ~f:Expr.mk_and) ]
          in
          {
            state with
            case_obligations = obligations @ state.case_obligations;
            mask =
              (if exact then state.mask else Callable.mask_union state.mask [ grant ]);
            exact_mask =
              (if exact then Callable.mask_union state.exact_mask [ grant ]
               else state.exact_mask);
            separation = union_separation state.separation conditions;
          }
  in
  let promote ~exact candidates state =
    (* A regional dependency grant stands for the invariants of its footprint. *)
    let* candidates =
      Rewriter.List.map candidates ~f:(fun (grant, conditions, cases) ->
          match (exact, fst grant) with
          | false, Callable.MaskHead.Dependencies _ ->
              let+ footprint = NamespaceInference.normalize_required draft [ grant ] in
              List.map footprint ~f:(fun entry -> (entry, conditions, cases))
          | _ -> Rewriter.return [ (grant, conditions, cases) ])
    in
    let candidates = List.concat candidates in
    Rewriter.List.fold_left candidates ~init:state
      ~f:(promote_candidate ~exact candidates)
  in
  let regional =
    List.map state.region_candidates ~f:(fun grant -> (grant, [], []))
    @ List.concat_map state.conditional_candidates ~f:(fun profile ->
        List.map profile.NamespaceContract.grants ~f:(fun grant ->
            (grant, profile.conditions, profile.cases)))
  in
  if supplied state required then Rewriter.return state
  else if exact then
    let* state =
      promote ~exact:true
        (List.map state.exact_candidates ~f:(fun grant -> (grant, [], [])))
        state
    in
    if NamespaceEntailment.covered ~by:state.exact_mask required then
      Rewriter.return state
    else promote ~exact:false regional state
  else promote ~exact:false regional state

(* Cross-namespace assumptions are lifted to whole families, without local binders, and
   keep their instances when the callable's precondition determines them. *)
let require_separation ~loc required (state : atomicity_check) =
  let stable args =
    List.for_all args ~f:(fun arg ->
        Set.is_subset (Expr.local_vars arg) ~of_:state.stable_formals)
  in
  let separation =
    List.concat_map required ~f:(fun (head, args) ->
        List.filter_map state.invs_opened ~f:(fun opened ->
            let opened_head = Callable.MaskHead.Invariant opened.inv_name in
            if
              Callable.equal_mask_head head opened_head
              ||
              match head with
              | Callable.MaskHead.Invariant name -> related state name opened.inv_name
              | Dependencies _ -> false
            then None
            else
              let required = (head, args) in
              let opened_entry = (opened_head, opened.inv_args) in
              let (left, _), (right, _), instance_left, instance_right =
                if Callable.compare_mask_head head opened_head < 0 then
                  (required, opened_entry, required, opened_entry)
                else (opened_entry, required, opened_entry, required)
              in
              let instances =
                Option.some_if
                  (stable args && stable opened.inv_args)
                  {
                    NamespaceContract.scope = state.scope;
                    instance_left = [ instance_left ];
                    instance_right = [ instance_right ];
                  }
              in
              Some
                {
                  NamespaceContract.left = [ (left, []) ];
                  right = [ (right, []) ];
                  loc;
                  instances;
                }))
  in
  { state with separation = union_separation state.separation separation }

(* Renders an open instance the way the [unfold] named it, e.g. [i(x)]. *)
let inv_to_string (inv : invs) : string =
  let name = Ident.to_string (QualIdent.unqualify inv.inv_name) in
  match inv.inv_args with
  | [] -> name
  | args ->
      name ^ "(" ^ String.concat ~sep:", " (List.map args ~f:Expr.to_source_string) ^ ")"

(* Something is still open at the end of a callable's body. Report it where the
   omission is actually detected -- the end of the body -- and point back at the
   [unfold]/[openAU] that opened it, which is the part of the program the reader
   has to go find. Anything else still open is named as a further related
   location rather than being left for a second run to discover. *)
let unclosed_error ~(body_loc : location) (state : atomicity_check) : 'a =
  let inv_entry inv =
    ( Printf.sprintf "Missing fold for unfolded invariant %s" (inv_to_string inv),
      inv.inv_loc,
      Printf.sprintf "%s was unfolded here" (inv_to_string inv) )
  in
  let au_entry au =
    let token = Expr.to_source_string au.source_token in
    ( Printf.sprintf "Missing commitAU or abortAU for open atomic update %s" token,
      au.au_loc,
      Printf.sprintf "%s was opened here" token )
  in
  let entries =
    List.map state.invs_opened ~f:inv_entry @ List.map state.au_opened ~f:au_entry
  in
  match entries with
  | [] -> Error.internal_error body_loc "unclosed_error called with nothing left open"
  | (msg, rel_loc, rel_msg) :: rest ->
      Error.fail_with
        ((Error.Verification Error.Unclosed, Loc.last_char body_loc, msg)
        :: (Error.RelatedLoc, rel_loc, rel_msg)
        :: List.map rest ~f:(fun (msg, rel_loc, _) -> (Error.RelatedLoc, rel_loc, msg)))

(* Whether every path through [stmt] ends in a return. *)
let rec always_returns (stmt : Stmt.t) =
  match stmt.stmt_desc with
  | Basic (Return _) -> true
  | Block { block_body; _ } -> List.exists block_body ~f:always_returns
  | Cond { cond_then; cond_else; _ } ->
      always_returns cond_then && always_returns cond_else
  | _ -> false

(* Whether no execution leaves [stmt]: it ends in [assume false]. *)
let rec ends_in_false (stmt : Stmt.t) =
  match stmt.stmt_desc with
  | Basic (Spec (Assume, { spec_form = App (Bool false, [], _); _ })) -> true
  | Block { block_body; _ } -> Option.exists (List.last block_body) ~f:ends_in_false
  | Cond { cond_then; cond_else; _ } -> ends_in_false cond_then && ends_in_false cond_else
  | _ -> false

let list_remove_first (lst : 'a list) ~(f : 'a -> bool) : 'a list =
  let rec go = function [] -> [] | x :: xs -> if f x then xs else x :: go xs in
  go lst

(* [lst] without its first element satisfying [f], if there is one. *)
let list_find_remove_first (lst : 'a list) ~(f : 'a -> bool) : 'a list option =
  let rec go before = function
    | [] -> None
    | x :: xs -> if f x then Some (List.rev_append before xs) else go (x :: before) xs
  in
  go [] lst

let same_au_contract (au1 : au_token) (au2 : au_token) : bool =
  QualIdent.equal au1.callable au2.callable

let same_open_au (au1 : au_token) (au2 : au_token) : bool =
  same_au_contract au1 au2 && Set.equal au1.au_origins au2.au_origins

(* Multiset equality of open instances; closes match by identity, so order is
   irrelevant. [Expr.compare] is stricter than [alpha_equal] only on bound
   variable names, which can merely cause a (sound) rejection. *)
let same_open_invs (l1 : invs list) (l2 : invs list) : bool =
  let sorted l =
    List.map l ~f:(fun inv -> Callable.invariant_mask_entry inv.inv_name inv.inv_args)
    |> List.sort ~compare:Callable.compare_mask_entry
  in
  List.equal (fun e1 e2 -> Callable.compare_mask_entry e1 e2 = 0) (sorted l1) (sorted l2)

(* At a join, [into]'s entries are carried forward, but each arm froze its own
   snapshot. Assignments, for the end of [from]'s arm, that copy [from]'s
   snapshots into [into]'s, so the kept snapshots are defined on both paths.
   Assumes [same_open_invs from into]; the reentrancy guard keeps the sort
   keys unique, so sorting pairs up matching instances. *)
let snapshot_sync_stmts ~loc ~(from : invs list) ~(into : invs list) : Stmt.t list =
  let sorted l =
    List.sort l ~compare:(fun i1 i2 ->
        Callable.compare_mask_entry
          (Callable.invariant_mask_entry i1.inv_name i1.inv_args)
          (Callable.invariant_mask_entry i2.inv_name i2.inv_args))
  in
  let copy ~src ~dst =
    if Expr.alpha_equal src dst then None
    else Some (Stmt.mk_assign ~loc ~is_init:true [ Expr.to_qual_ident dst ] src)
  in
  List.concat_map
    (List.zip_exn (sorted from) (sorted into))
    ~f:(fun (src, dst) ->
      let snapshot =
        if not (Expr.is_ident dst.inv_snapshot) then None
        else copy ~src:src.inv_snapshot ~dst:dst.inv_snapshot
      in
      List.filter_opt
        [ snapshot; copy ~src:src.inv_updated_flag ~dst:dst.inv_updated_flag ])

(* Synchronize the open AU's frozen inputs, witnesses and update flag. *)
let au_snapshot_sync_stmts ~loc ~(from : au_token list) ~(into : au_token list) :
    Stmt.t list =
  List.concat_map (List.zip_exn from into) ~f:(fun (src, dst) ->
      List.filter_map
        [
          (src.au_input_snapshot, dst.au_input_snapshot);
          (src.au_implicit_snapshot, dst.au_implicit_snapshot);
          (src.au_updated_flag, dst.au_updated_flag);
        ]
        ~f:(fun (src, dst) ->
          if Expr.alpha_equal src dst then None
          else Some (Stmt.mk_assign ~loc ~is_init:true [ Expr.to_qual_ident dst ] src)))

(* A tracked mask entry's argument expressions are plain references to
   whatever program variables were in scope when the entry was established
   (the callable's own formals, seeded at entry; or a fresh local, added by
   a [fold]) -- never frozen the way [inv_snapshot] freezes an *open*
   instance's identity. If one of those variables is later reassigned, the
   entry becomes stale: it still syntactically names the same variable, but
   that variable no longer denotes the value the credit was actually about,
   and a later [Unfold]/[Call] could trivially, wrongly, syntactically
   match against it. Dropping any entry that mentions a just-written
   variable is always sound (never wrong to have less credit) and closes
   that gap -- e.g. `unfold i(x); y := x; foo(y, y)`, exploiting a stale
   `(i, [y])` entry to make a reentrant unfold of `i(x)` inside `foo` look
   like it's opening an unrelated, still-available instance. *)
let drop_mask_entries_mentioning (assigned : IdentSet.t) (mask : Callable.mask) :
    Callable.mask =
  List.filter mask ~f:(fun (_, args) ->
      List.for_all args ~f:(fun arg ->
          Set.is_empty (Set.inter (Expr.local_vars arg) assigned)))

(* Given a candidate mask-entry's argument prefix and the full argument list
   of the instance being opened, [None] means the candidate is too long to
   possibly cover the target (statically disjoint, no SMT needed); [Some
   conds] means it could cover it, with [conds] the (possibly empty) list of
   ground equalities that must hold at positions that aren't already
   syntactically [alpha_equal] -- this is the mask-membership half of the
   matching procedure. *)
let membership_conditions ~loc ~(candidate : Expr.t list) ~(target : Expr.t list) :
    Expr.t list option =
  let k = List.length candidate in
  if k > List.length target then None
  else
    let target_prefix = List.take target k in
    Some
      (List.filter_map (List.zip_exn candidate target_prefix) ~f:(fun (c, t) ->
           if Expr.alpha_equal c t then None else Some (Expr.mk_eq ~loc c t)))

(* [call] with the variables [vars] for the implicit arguments [omitted] it omits. *)
let completed_call decl call (omitted : Type.var_decl list) (vars : Type.var_decl list) =
  let values = List.zip_exn omitted vars in
  Callable.fill_implicit_args decl call ~fill:(fun formal ->
      List.find_map values ~f:(fun ((omitted : Type.var_decl), var) ->
          Option.some_if
            (Ident.equal omitted.var_name formal.Type.var_name)
            (Expr.from_var_decl var)))

(** A ghost bind of fresh variables to the arguments of the implicit formals [omitted]
    that [call] of [decl] omits, as its precondition determines them, and [call] with the
    variables as those arguments. *)
let bind_omitted_args ~loc (decl : Callable.call_decl) (call_desc : Stmt.call_desc)
    (omitted : Type.var_decl list) : (Stmt.t * Stmt.call_desc, 'a) Rewriter.t_ext =
  let open Rewriter.Syntax in
  let+ witnesses =
    Rewriter.List.map omitted ~f:(fun var ->
        let var =
          {
            var with
            Type.var_name = Ident.fresh loc var.var_name.ident_name;
            var_loc = loc;
            var_implicit = false;
            var_const = false;
          }
        in
        let+ () =
          Rewriter.introduce_symbol
            (Module.VarDef { var_decl = var; var_init = None; var_is_free = NotFree })
        in
        var)
  in
  let completed =
    Callable.fill_implicit_args decl call_desc ~fill:(fun formal ->
        List.zip_exn omitted witnesses
        |> List.find_map ~f:(fun ((omitted : Type.var_decl), witness) ->
            Option.some_if
              (Ident.equal omitted.var_name formal.Type.var_name)
              (Expr.from_var_decl witness)))
  in
  let subst =
    Callable.call_arguments decl completed
    |> List.map ~f:(fun (var, arg) -> (QualIdent.from_ident var.Type.var_name, arg))
    |> Map.of_alist_exn (module QualIdent)
  in
  let spec_error =
    List.find_map decl.call_decl_precond ~f:(fun spec ->
        if List.is_empty spec.Stmt.spec_error then None else Some spec.spec_error)
    |> Option.value ~default:[]
  in
  let precondition =
    List.map decl.call_decl_precond ~f:(fun spec ->
        Expr.alpha_renaming spec.Stmt.spec_form subst)
    |> Expr.mk_and ~loc |> Stmt.mk_spec ~spec_error
  in
  let bind =
    Stmt.mk_bind ~loc
      (List.map witnesses ~f:(fun var -> QualIdent.from_ident var.Type.var_name))
      precondition
  in
  (bind, completed)

(* The renaming of [decl]'s formals to the arguments [call] gives them. *)
let argument_renaming decl call =
  List.fold
    (Callable.call_arguments decl call)
    ~init:(Map.empty (module QualIdent))
    ~f:(fun renaming ((formal : Type.var_decl), arg) ->
      Map.set renaming ~key:(QualIdent.from_ident formal.var_name) ~data:arg)

(* The renaming of [decl]'s formals to the arguments [call] gives them, and the formals
   given one: an omitted implicit argument has none. *)
let call_formal_actual_alignment (decl : Callable.call_decl) (call : Stmt.call_desc) =
  let arguments = Callable.call_arguments decl call in
  ( argument_renaming decl call,
    List.map arguments ~f:(fun ((formal : Type.var_decl), _) -> formal.var_name)
    |> Set.of_list (module Ident) )

(* The renaming of [decl]'s formals and results to [call]'s, and whether an expression
   is in terms of the call's own values. Omitted inputs and inputs overwritten by a
   return are not. *)
let call_instantiation (decl : Callable.call_decl) (call : Stmt.call_desc) =
  let formal_map, resolved = call_formal_actual_alignment decl call in
  let overwritten = Set.of_list (module QualIdent) call.call_lhs in
  let unsafe_inputs =
    Map.fold formal_map
      ~init:(Set.empty (module Ident))
      ~f:(fun ~key:formal ~data:actual unsafe ->
        if Set.is_empty (Set.inter overwritten (Expr.symbols actual)) then unsafe
        else Set.add unsafe (QualIdent.unqualify formal))
  in
  let renaming, resolved =
    match
      List.fold2 decl.call_decl_returns call.call_lhs ~init:(formal_map, resolved)
        ~f:(fun (renaming, resolved) ret lhs ->
          ( Map.set renaming
              ~key:(QualIdent.from_ident ret.Type.var_name)
              ~data:(Expr.mk_var ~typ:ret.var_type lhs),
            Set.add resolved ret.var_name ))
    with
    | Ok aligned -> aligned
    | Unequal_lengths -> (formal_map, resolved)
  in
  let instantiable expression =
    let variables = Expr.local_vars expression in
    Set.is_empty (Set.inter variables unsafe_inputs)
    && Set.is_subset variables ~of_:resolved
  in
  (renaming, instantiable)

let instantiate_grants (decl : Callable.call_decl) (call : Stmt.call_desc) grants =
  let renaming, instantiable = call_instantiation decl call in
  List.filter_map grants ~f:(fun (head, args) ->
      if not (List.for_all args ~f:instantiable) then None
      else Some (head, List.map args ~f:(fun arg -> Expr.alpha_renaming arg renaming)))
  |> Callable.mask_canon

(* The cases of a grant at [call], unless one is not in terms of the call's values. *)
let instantiate_cases (decl : Callable.call_decl) (call : Stmt.call_desc) cases =
  let renaming, instantiable = call_instantiation decl call in
  Option.some_if
    (List.for_all cases ~f:instantiable)
    (List.map cases ~f:(fun case -> Expr.alpha_renaming case renaming))

(* Every parameter before [;], including implicit formals, indexes identity. *)
let identity_arity (qi : QualIdent.t) ~(default : int) : (int, 'a) Rewriter.t_ext =
  let open Rewriter.Syntax in
  let+ symbol = Rewriter.find qi in
  match Rewriter.Symbol.orig_symbol symbol with
  | CallDef { call_decl = { call_decl_formals; _ }; _ } -> List.length call_decl_formals
  | _ -> default

(* The callee's mask [mask] at [call], whose omitted implicit arguments leave entries
   referring to the callee's own formals, which must never reach the caller's checks, and
   [call] with the arguments this pins:
   1. An identity position that is an omitted implicit formal is pinned to the argument
      of the one instance of the caller's mask agreeing on the resolved prefix, unless
      the mask covers the entry without it. The callee's precondition is then checked
      for that argument, as for one written at the call.
   2. If what is unresolved lies within the declaration's implicit parameters only
      (after its `;`), a candidate of the caller's mask stands for it: [Lowering]'s
      `pred_valid$<qi>` lemma makes two held instances agreeing on the explicit
      parameters agree on the implicit ones.
   3. Otherwise the entry is truncated to its resolved prefix, a coarser but sound
      requirement, as [Masks.truncate_to_formal_expressible] does for an atomic spec's
      implicit formals.
   If an omitted formal occurs within a larger argument, such as a projection, all
   omitted formals are first bound from the precondition, unless the callee is atomic;
   the statements returned do so. *)
let unify_omitted_implicit_mask ~loc ~(ambient_mask : Callable.mask)
    ~(call_decl : Callable.call_decl) ~(call : Stmt.call_desc) (mask : Callable.mask) :
    (Callable.mask * Stmt.call_desc * Stmt.t list, 'a) Rewriter.t_ext =
  let open Rewriter.Syntax in
  let nested =
    if Callable.is_atomic call_decl then []
    else
      let nested_vars =
        List.concat_map mask ~f:(fun (_, args) ->
            List.concat_map args ~f:(function
              | App (Var _, [], _) -> []
              | arg -> Set.to_list (Expr.local_vars arg)))
        |> Set.of_list (module Ident)
      in
      let omitted = Callable.omitted_formals call_decl call in
      if
        List.exists omitted ~f:(fun (formal : Type.var_decl) ->
            Set.mem nested_vars formal.var_name)
      then omitted
      else []
  in
  let* binds, call =
    match nested with
    | [] -> Rewriter.return ([], call)
    | _ :: _ ->
        let+ bind, call = bind_omitted_args ~loc call_decl call nested in
        ([ bind ], call)
  in
  let resolved_length resolved args =
    List.length
      (List.take_while args ~f:(fun arg ->
           Set.is_subset (Expr.local_vars arg) ~of_:resolved))
  in
  let matching head args prefix =
    List.filter ambient_mask ~f:(fun (head', cand_args) ->
        Callable.equal_mask_head head' head
        && List.length cand_args = List.length args
        &&
        match
          List.for_all2 prefix
            (List.take cand_args (List.length prefix))
            ~f:Expr.alpha_equal
        with
        | Ok b -> b
        | Unequal_lengths -> false)
  in
  (* An identity argument that is an omitted implicit formal is pinned to the one
     instance of the caller's mask it can stand for, unless the mask covers the entry
     without it. The precondition is then checked for that argument. *)
  let pin call (head, args) =
    let renaming, resolved = call_formal_actual_alignment call_decl call in
    let resolved_len = resolved_length resolved args in
    if resolved_len = List.length args then Rewriter.return call
    else
      let+ n_formals =
        identity_arity (Callable.mask_head_name head) ~default:(List.length args)
      in
      let prefix =
        List.map (List.take args resolved_len) ~f:(fun e ->
            Expr.alpha_renaming e renaming)
      in
      let covered =
        List.exists ambient_mask ~f:(fun (head', cand_args) ->
            Callable.equal_mask_head head' head && List.length cand_args <= resolved_len)
      in
      let omitted = Callable.omitted_formals call_decl call in
      match matching head args prefix with
      | [ (_, cand_args) ] when resolved_len < n_formals && not covered ->
          let pins =
            List.filter_mapi args ~f:(fun i arg ->
                match arg with
                | App (Var qi, [], _) when i >= resolved_len ->
                    List.find omitted ~f:(fun (formal : Type.var_decl) ->
                        QualIdent.is_local qi
                        && Ident.equal formal.var_name (QualIdent.unqualify qi))
                    |> Option.map ~f:(fun formal -> (formal, List.nth_exn cand_args i))
                | _ -> None)
          in
          Callable.fill_implicit_args call_decl call ~fill:(fun formal ->
              List.find_map pins ~f:(fun ((pinned : Type.var_decl), value) ->
                  Option.some_if (Ident.equal pinned.var_name formal.Type.var_name) value))
      | _ -> call
  in
  let* call = Rewriter.List.fold_left mask ~init:call ~f:pin in
  let renaming_map, resolved = call_formal_actual_alignment call_decl call in
  let+ mask =
    Rewriter.List.map mask ~f:(fun (head, args) ->
        let resolved_len = resolved_length resolved args in
        let substituted =
          List.map args ~f:(fun e -> Expr.alpha_renaming e renaming_map)
        in
        if resolved_len = List.length args then Rewriter.return (head, substituted)
        else
          let known_prefix = List.take substituted resolved_len in
          let truncated = (head, known_prefix) in
          let+ n_formals =
            identity_arity (Callable.mask_head_name head) ~default:(List.length args)
          in
          if resolved_len < n_formals then truncated
          else
            match matching head args known_prefix with
            | (_, cand_args) :: _ -> (head, cand_args)
            | [] -> truncated)
  in
  (mask, call, binds)

(* [args] identifies an instance of [opened]'s declaration, possibly by a
   prefix of its arguments only. [Error ()] means every position is
   syntactically identical to [opened]'s: possibly the same instance, so
   reject. [Ok cond] is the disjunction of disequalities at the remaining
   positions -- discharging it proves the two instances are disjoint. The
   disequalities are against [opened]'s snapshot, not its [inv_args]: a
   variable in those may have been reassigned since the [unfold]. This is
   the disjointness half of the matching procedure. *)
let disjointness_condition ~loc ?positions (args : Expr.t list) (opened : invs) :
    (Expr.t, unit) Result.t =
  let positions =
    Option.value positions
      ~default:(List.init (List.length opened.inv_identity_args) ~f:Fn.id)
  in
  let positions = List.take positions (List.length args) in
  let args = List.take args (List.length positions) in
  let diffs =
    List.filter_map (List.zip_exn args positions) ~f:(fun (a, i) ->
        let b = List.nth_exn opened.inv_identity_args i in
        if Expr.alpha_equal a b then None
        else
          Some
            (Expr.mk_not ~loc
               (Expr.mk_eq ~loc a (Expr.mk_tuple_lookup ~loc opened.inv_snapshot i))))
  in
  match diffs with [] -> Error () | _ -> Ok (Expr.mk_or ~loc diffs)

(* Finds which (if any) already-open instance of [inv_name] a [fold]
   supplying [use_args] closes: an exact syntactic ([alpha_equal]) match if
   one exists (unambiguous), else -- since multiple instances of the same
   declaration can be open at once -- the first candidate found, relying on
   the drift-detecting snapshot-equality assert below to reject a wrong
   guess. [None] means this is a fresh allocation, not a close. *)
let find_matching_open_inv (atomicity_state : atomicity_check) (inv_name : QualIdent.t)
    (use_args : Expr.t list) : invs option =
  let candidates =
    List.filter atomicity_state.invs_opened ~f:(fun inv ->
        QualIdent.equal inv.inv_name inv_name)
  in
  match
    List.find candidates ~f:(fun inv -> List.equal Expr.alpha_equal inv.inv_args use_args)
  with
  | Some inv -> Some inv
  | None -> List.hd candidates

let take_atomic_step ~loc (state : atomicity_check) : atomicity_check =
  if state.in_atomic_block then state
  else if List.is_empty state.au_opened && List.is_empty state.invs_opened then state
  else
    match state.atomic_step_taken with
    | false -> { state with atomic_step_taken = true }
    | true ->
        Error.verification_error ~code:Error.Atomicity loc
          "Attempting to take more than one atomic step with an open invariant or atomic \
           update"

let take_non_atomic_step ~loc (state : atomicity_check) : atomicity_check =
  if state.in_atomic_block then state
  else if List.is_empty state.au_opened && List.is_empty state.invs_opened then state
  else
    Error.verification_error ~code:Error.Atomicity loc
      "Cannot take a non-atomic step while an invariant or atomic update is open"

(* An extension statement is opaque here -- this pass has to run before the
   lowering that would reveal what it does, since e.g. a `cas` lowers to a read
   plus a conditional write yet is a single machine instruction. So the active
   extension declares the cost; see [Stmt.stmt_atomicity]. *)
let take_ext_step ~loc (atomicity : Stmt.stmt_atomicity) (state : atomicity_check) :
    atomicity_check =
  match atomicity with
  | NoStep -> state
  | AtomicStep -> take_atomic_step ~loc state
  | NonAtomicStep -> take_non_atomic_step ~loc state

(* Records a ghost update for every open instance, with the assignments that set their
   flags. *)
let mark_ghost_update ~loc (state : atomicity_check) : atomicity_check * Stmt.t list =
  let set_flag flag =
    Stmt.mk_assign ~loc [ Expr.to_qual_ident flag ] (Expr.mk_bool ~loc true)
  in
  ( {
      state with
      invs_opened =
        List.map state.invs_opened ~f:(fun inv -> { inv with inv_updated = true });
      au_opened = List.map state.au_opened ~f:(fun au -> { au with au_updated = true });
    },
    List.map state.invs_opened ~f:(fun inv -> set_flag inv.inv_updated_flag)
    @ List.map state.au_opened ~f:(fun au -> set_flag au.au_updated_flag) )

(* [into]'s open instances, each marked updated if it was updated in [from] too. *)
let join_ghost_updates ~(from : invs list) (into : invs list) : invs list =
  List.map into ~f:(fun inv ->
      let updated_in_from =
        List.exists from ~f:(fun other ->
            other.inv_updated
            && QualIdent.equal other.inv_name inv.inv_name
            && List.equal Expr.alpha_equal other.inv_args inv.inv_args)
      in
      { inv with inv_updated = inv.inv_updated || updated_in_from })

(* As [join_ghost_updates], for the open atomic update. *)
let join_au_updates ~(from : au_token list) (into : au_token list) : au_token list =
  List.map2_exn from into ~f:(fun src dst ->
      {
        dst with
        au_updated = dst.au_updated || src.au_updated;
        au_origins = Set.union src.au_origins dst.au_origins;
      })

(* A fresh ghost flag recording ghost updates, with its initialization to false. *)
let fresh_updated_flag ~loc (name : string) : (Expr.t * Stmt.t, 'a) Rewriter.t_ext =
  let open Rewriter.Syntax in
  let flag_decl = Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc name) Type.bool in
  let+ () =
    Rewriter.introduce_symbol
      (Module.VarDef { var_decl = flag_decl; var_init = None; var_is_free = NotFree })
  in
  let flag = Expr.from_var_decl flag_decl in
  ( flag,
    Stmt.mk_assign ~loc ~is_init:true
      [ Expr.to_qual_ident flag ]
      (Expr.mk_bool ~loc false) )

(* If nothing is open, makes the opening of an atomic update or invariant that writes
   [written] the outermost one, with the assignment of its fresh marker. *)
let open_outermost ~loc ~(written : Ident.t list) (state : atomicity_check) :
    (atomicity_check * Stmt.t list, 'a) Rewriter.t_ext =
  let open Rewriter.Syntax in
  if not (List.is_empty state.au_opened && List.is_empty state.invs_opened) then
    Rewriter.return (state, [])
  else
    let marker_decl =
      Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$opening") Type.bool
    in
    let+ () =
      Rewriter.introduce_symbol
        (Module.VarDef { var_decl = marker_decl; var_init = None; var_is_free = NotFree })
    in
    let marker = marker_decl.var_name in
    ( {
        state with
        openings =
          [ { marker; opening_loc = loc; since = Set.of_list (module Ident) written } ];
        markers = marker :: state.markers;
      },
      [
        Stmt.mk_assign ~loc ~is_init:true
          [ QualIdent.from_ident marker ]
          (Expr.mk_bool ~loc true);
      ] )

(* The locals [stmt] writes, initializations included, except those of the statements
   nested in it. *)
let vars_written ~ext_hooks (stmt : Stmt.t) : Ident.t list =
  let locals qis =
    List.filter_map qis ~f:(fun qi ->
        Option.some_if (QualIdent.is_local qi) (QualIdent.unqualify qi))
  in
  match stmt.stmt_desc with
  | Basic (VarDef var_def) -> [ var_def.var_decl.var_name ]
  | Basic (Assign assign_desc) -> locals assign_desc.assign_lhs
  | Basic (Bind bind_desc) -> locals bind_desc.bind_lhs
  | Basic (New new_desc) -> locals [ new_desc.new_lhs ]
  | Basic (FieldRead field_read_desc) -> locals [ field_read_desc.field_read_lhs ]
  | Basic (Havoc havoc_desc) -> locals [ havoc_desc.havoc_var ]
  | Basic (Snapshot x) -> locals [ x ]
  | Basic (Call call_desc) -> locals call_desc.call_lhs
  | Basic (Use { use_kind = Unfold; use_witnesses_or_binds; _ }) ->
      List.map use_witnesses_or_binds ~f:fst
  | Basic (AUAction { auaction_kind = BindAU target }) -> locals [ target ]
  | Basic (AUAction { auaction_kind = OpenAU opened }) ->
      List.concat_map opened.lhs ~f:(fun expr -> Set.to_list (Expr.local_vars expr))
  | Basic (BasicStmtExt (stmt_ext, args)) ->
      ext_hooks.Rewriter.basic_stmt_ext_local_vars_modified stmt_ext args
  | StmtExt stmt_ext -> ext_hooks.Rewriter.stmt_ext_local_vars_modified stmt_ext
  | Basic (Reveal _ | Use _ | Spec _ | FieldWrite _ | Fpu _ | Return _ | AUAction _)
  | Block _ | Cond _ | Loop _ ->
      []

(* The locals [stmt] or any statement nested in it writes. *)
let rec vars_written_within ~ext_hooks (stmt : Stmt.t) : Ident.t list =
  let nested =
    match stmt.stmt_desc with
    | Block block -> List.concat_map block.block_body ~f:(vars_written_within ~ext_hooks)
    | Cond cond ->
        vars_written_within ~ext_hooks cond.cond_then
        @ vars_written_within ~ext_hooks cond.cond_else
    | Loop loop ->
        vars_written_within ~ext_hooks loop.loop_prebody
        @ vars_written_within ~ext_hooks loop.loop_postbody
    | Basic _ | StmtExt _ -> []
  in
  vars_written ~ext_hooks stmt @ nested

(* The openings of both paths, with the locals written since on either. *)
let join_openings (l1 : opening list) (l2 : opening list) : opening list =
  List.fold l2 ~init:l1 ~f:(fun acc op2 ->
      match List.find acc ~f:(fun op1 -> Ident.equal op1.marker op2.marker) with
      | None -> acc @ [ op2 ]
      | Some _ ->
          List.map acc ~f:(fun op1 ->
              if Ident.equal op1.marker op2.marker then
                { op1 with since = Set.union op1.since op2.since }
              else op1))

(* The claims of both paths. An opening before the branches must be claimed on both or
   neither if its claim gives up the call's ordinary precondition, since that happens at
   the opening, before the branch is known. *)
let join_claims ~(before : atomicity_check) (then_claims : claim list)
    (else_claims : claim list) : claim list =
  let is_claimed claims marker =
    List.find claims ~f:(fun c -> Ident.equal c.claimed marker)
  in
  List.iter before.openings ~f:(fun opening ->
      let fresh claims =
        Option.filter (is_claimed claims opening.marker) ~f:(fun c ->
            Option.is_none (is_claimed before.claims c.claimed))
      in
      match (fresh then_claims, fresh else_claims) with
      | Some c, None | None, Some c ->
          if c.gives_up then
            Error.fail_with
              [
                ( Error.Verification Error.Abortable_call,
                  c.claim_loc,
                  "This atomic call gives up its ordinary precondition where the atomic \
                   update or invariant open around it was opened, which every branch \
                   must then do; open it within this branch instead" );
                (Error.RelatedLoc, opening.opening_loc, "It was opened here");
              ]
      | _ -> ());
  List.fold else_claims ~init:then_claims ~f:(fun acc c2 ->
      match is_claimed acc c2.claimed with
      | None -> c2 :: acc
      | Some c1 when Poly.equal c1.claim_loc c2.claim_loc -> acc
      | Some c1 ->
          Error.fail_with
            [
              ( Error.Verification Error.Abortable_call,
                c2.claim_loc,
                "Two atomic calls give up their ordinary preconditions where the same \
                 atomic update or invariant was opened; open it within each branch \
                 instead" );
              (Error.RelatedLoc, c1.claim_loc, "The other atomic call");
            ])

(* The common oldest part of two paths' predicate steps. *)
let common_pred_steps (l1 : pred_step list) (l2 : pred_step list) : pred_step list =
  let same p1 p2 =
    Poly.equal p1.pred_kind p2.pred_kind
    && Expr.alpha_equal (pred_instance p1) (pred_instance p2)
  in
  let rec common acc = function
    | p1 :: l1, p2 :: l2 when same p1 p2 -> common (p1 :: acc) (l1, l2)
    | _ -> acc
  in
  common [] (List.rev l1, List.rev l2)

(* Maps the formals of [au]'s callable to the arguments it was opened with. *)
let au_renaming (callable_decl : Callable.call_decl) (au : au_token) :
    Expr.t Map.M(QualIdent).t =
  let inputs, witnesses = Callable.au_formals callable_decl in
  List.fold2_exn (inputs @ witnesses)
    (au.callable_args @ au.implicit_bound_vars)
    ~init:(Map.empty (module QualIdent))
    ~f:(fun acc_map formal_arg actual_arg ->
      Map.add_exn acc_map ~key:(QualIdent.from_ident formal_arg.var_name) ~data:actual_arg)

(* A logically atomic callee may abort and retry any number of times, handing back its
   atomic precondition each time but keeping its ordinary one for the whole call. The
   caller's resources at the outermost opening of what is open around the call are
   split there: the ordinary precondition is given up to the callee, and a snapshot of
   the rest is taken, which each abort must restore. Both happen at the opening's
   marker, which this call claims (see [opening]); here, the atomic precondition is given
   up once, and the checking branch inhales it, undoes the predicate folds and unfolds
   since the opening, closes the open invariants, aborts the open atomic update and gives up the
   snapshot. The call itself gives up neither precondition again.

   If the ordinary precondition is pure, nothing is given up at the opening, and only if
   an update or instance had a ghost update since it was opened is anything checked.
   Implicit arguments the call omits are bound where the precondition mentioning them is
   given up, and passed explicitly. *)
let abort_check ~loc (call_decl : Callable.call_decl) (call_desc : Stmt.call_desc)
    (state : atomicity_check) :
    (Stmt.t list * Stmt.call_desc * atomicity_check, atomicity_check) Rewriter.t_ext =
  let open Rewriter.Syntax in
  let ordinary_precond, atomic_precond =
    List.partition_tf call_decl.call_decl_precond ~f:(fun spec -> not spec.spec_atomic)
  in
  let takes =
    List.exists ordinary_precond ~f:(fun spec ->
        not (Type.equal (Expr.to_type spec.spec_form |> Type.set_ghost false) Type.bool))
  in
  let checked =
    if takes then state.invs_opened
    else List.filter state.invs_opened ~f:(fun inv -> inv.inv_updated)
  in
  let checked_aus =
    if takes then state.au_opened
    else List.filter state.au_opened ~f:(fun au -> au.au_updated)
  in
  if List.is_empty checked && List.is_empty checked_aus then
    Rewriter.return ([], call_desc, state)
  else
    let fresh_ghost_var name typ =
      let var_decl = Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc name) typ in
      let+ () =
        Rewriter.introduce_symbol
          (Module.VarDef { var_decl; var_init = None; var_is_free = NotFree })
      in
      var_decl
    in
    let omitted = Callable.omitted_formals call_decl call_desc in
    let* omitted_vars =
      Rewriter.List.map omitted ~f:(fun formal ->
          fresh_ghost_var formal.Type.var_name.ident_name formal.var_type)
    in
    let completed = completed_call call_decl call_desc omitted omitted_vars in
    let renaming = argument_renaming call_decl completed in
    let instantiate (spec : Stmt.spec) = Expr.alpha_renaming spec.spec_form renaming in
    let bind (vars : var_decl list) (specs : Stmt.spec list) =
      match (vars, specs) with
      | [], _ | _, [] -> []
      | _ :: _, spec :: _ ->
          [
            Stmt.mk_bind ~loc
              (List.map vars ~f:(fun var -> QualIdent.from_ident var.var_name))
              (Stmt.mk_spec ~spec_error:spec.spec_error
                 (Expr.mk_and (List.map specs ~f:instantiate)));
          ]
    in
    (* Omitted implicit arguments the ordinary precondition mentions are bound where it
       is given up. *)
    let ordinary_omitted, other_omitted =
      if not takes then ([], omitted_vars)
      else
        let mentioned =
          List.fold ordinary_precond
            ~init:(Set.empty (module Ident))
            ~f:(fun acc spec -> Set.union acc (Expr.local_vars spec.spec_form))
        in
        List.partition_tf (List.zip_exn omitted omitted_vars) ~f:(fun (formal, _) ->
            Set.mem mentioned formal.Type.var_name)
        |> fun (ordinary, other) -> (List.map ordinary ~f:snd, List.map other ~f:snd)
    in
    let* callee = Rewriter.resolve call_desc.call_name in
    let exhale_preconditions ?spec_error atomic =
      List.filter_mapi call_decl.call_decl_precond ~f:(fun i spec ->
          Option.some_if
            (Bool.equal spec.spec_atomic atomic)
            (Stmt.mk_exhale_expr ~loc ?name:spec.spec_name
               ~spec_error:(Option.value spec_error ~default:spec.spec_error)
               ~spec_source:(callee, i) (instantiate spec)))
    in
    let opening_loc =
      match state.openings with
      | opening :: _ -> opening.opening_loc
      | [] ->
          Error.internal_error loc
            "An atomic update or invariant is open without an opening"
    in
    (* Given up at the opening, the ordinary precondition can't mention a local written
       since. *)
    let () =
      if takes then
        let mentioned =
          Set.diff
            (List.fold ordinary_precond
               ~init:(Set.empty (module Ident))
               ~f:(fun acc spec -> Set.union acc (Expr.local_vars (instantiate spec))))
            (Set.of_list
               (module Ident)
               (List.map ordinary_omitted ~f:(fun var -> var.var_name)))
        in
        List.iter state.openings ~f:(fun opening ->
            match Set.choose (Set.inter mentioned opening.since) with
            | None -> ()
            | Some var ->
                Error.fail_with
                  [
                    ( Error.Verification Error.Abortable_call,
                      loc,
                      Printf.sprintf
                        "The ordinary precondition of this atomic call is given up where \
                         the atomic update or invariant open around it was opened, but \
                         it depends on %s, which is written since"
                        (Ident.name var) );
                    (Error.RelatedLoc, opening.opening_loc, "It was opened here");
                  ])
    in
    let* frame = fresh_ghost_var ProgUtils.abort_frame_prefix Type.perm in
    let setup =
      (if takes then
         let spec_error =
           [
             Stmt.mk_const_spec_error
               ( Error.Verification Error.Precondition,
                 loc,
                 "A precondition may not hold for this call where the atomic update or \
                  invariant open around it was opened, which is where it is given up" );
             Stmt.mk_const_spec_error (Error.RelatedLoc, opening_loc, "It was opened here");
           ]
         in
         bind ordinary_omitted ordinary_precond @ exhale_preconditions ~spec_error false
       else [])
      @ [
          Stmt.
            {
              stmt_desc = Basic (Snapshot (QualIdent.from_ident frame.var_name));
              stmt_loc = loc;
            };
        ]
    in
    let state =
      {
        state with
        claims =
          List.map state.openings ~f:(fun opening ->
              { claimed = opening.marker; claim_loc = loc; gives_up = takes; setup })
          @ state.claims;
      }
    in
    let exhale_stmts =
      if takes then bind other_omitted atomic_precond @ exhale_preconditions true
      else
        bind other_omitted call_decl.call_decl_precond
        @ exhale_preconditions false @ exhale_preconditions true
    in
    let inhale_atomic_stmts =
      List.map atomic_precond ~f:(fun spec -> Stmt.mk_inhale_expr ~loc (instantiate spec))
    in
    (* Each step is undone, most recent first; each refolded instance is asserted, which
       lets a later refold find witnesses in it. *)
    let undo_unfold pred =
      let fold =
        Stmt.
          {
            stmt_desc =
              Basic
                (Use
                   {
                     use_kind = Fold;
                     use_quantifier = pred.pred_quantifier;
                     use_name = pred.pred_name;
                     use_args = pred.pred_args;
                     use_witnesses_or_binds = pred.pred_witnesses;
                     use_declarations = [];
                     use_initializations = [];
                     use_spec_error =
                       [
                         Stmt.mk_const_spec_error
                           ( Error.Verification Error.Abortable_call,
                             loc,
                             "A predicate unfolded around this atomic call may not be \
                              refoldable if the call aborts" );
                         Stmt.mk_const_spec_error
                           ( Error.RelatedLoc,
                             pred.pred_loc,
                             "This predicate may not be refoldable if the call aborts" );
                       ];
                   });
            stmt_loc = loc;
          }
      in
      [ fold; Stmt.mk_assert_expr ~loc (Expr.set_loc (pred_instance pred) loc) ]
    in
    let undo_fold pred =
      Stmt.
        {
          stmt_desc =
            Basic
              (Use
                 {
                   use_kind = Unfold;
                   use_quantifier = pred.pred_quantifier;
                   use_name = pred.pred_name;
                   use_args = pred.pred_args;
                   use_witnesses_or_binds = [];
                   use_declarations = [];
                   use_initializations = [];
                   use_spec_error =
                     [
                       Stmt.mk_const_spec_error
                         ( Error.Verification Error.Abortable_call,
                           loc,
                           "A predicate folded around this atomic call may not be \
                            unfoldable if the call aborts" );
                       Stmt.mk_const_spec_error
                         ( Error.RelatedLoc,
                           pred.pred_loc,
                           "This predicate may not be unfoldable if the call aborts" );
                     ];
                 });
          stmt_loc = loc;
        }
    in
    let refold_stmts =
      List.concat_map state.pred_steps ~f:(fun pred ->
          match pred.pred_kind with
          | Unfold -> undo_unfold pred
          | Fold -> [ undo_fold pred ])
    in
    let* fold_stmts =
      Rewriter.List.map checked ~f:(fun inv ->
          let* symbol = Rewriter.find inv.inv_resource_name in
          let+ decl = Rewriter.Symbol.reify_callable_decl symbol in
          let arity =
            List.length decl.call_decl_formals + List.length decl.call_decl_returns
          in
          let use_args =
            List.init arity ~f:(fun i -> Expr.mk_tuple_lookup ~loc inv.inv_snapshot i)
          in
          let fold =
            Stmt.
              {
                stmt_desc =
                  Basic
                    (Use
                       {
                         use_kind = Fold;
                         use_quantifier = None;
                         use_name = inv.inv_resource_name;
                         use_args;
                         use_witnesses_or_binds = [];
                         use_declarations = [];
                         use_initializations = [];
                         use_spec_error =
                           [
                             Stmt.mk_const_spec_error
                               ( Error.Verification Error.Abortable_call,
                                 loc,
                                 "An invariant open around this atomic call may not be \
                                  closable if the call aborts" );
                             Stmt.mk_const_spec_error
                               ( Error.RelatedLoc,
                                 inv.inv_loc,
                                 "This invariant may not be closable again if the call \
                                  aborts" );
                           ];
                       });
                stmt_loc = loc;
              }
          in
          if takes then fold
          else
            Stmt.mk_cond ~loc (Some inv.inv_updated_flag) fold
              (Stmt.mk_block_stmt ~loc []))
    in
    (* As [abortAU]: the atomic precondition is given up and the update's token, which
       the snapshot holds, is taken back. *)
    let* abort_au_stmts =
      let+ stmts =
        Rewriter.List.map state.au_opened ~f:(fun au ->
            let* symbol = Rewriter.find au.callable in
            let+ decl = Rewriter.Symbol.reify_callable_decl symbol in
            let renaming = au_renaming decl au in
            let exhales =
              List.filter_map decl.call_decl_precond ~f:(fun spec ->
                  if not spec.spec_atomic then None
                  else
                    let spec_error =
                      [
                        Stmt.mk_const_spec_error
                          ( Error.Verification Error.Abortable_call,
                            loc,
                            "The atomic update open around this atomic call may not be \
                             abortable if the call aborts" );
                        Stmt.mk_const_spec_error
                          ( Error.RelatedLoc,
                            au.au_loc,
                            "This atomic update may not be abortable if the call aborts"
                          );
                      ]
                    in
                    Some
                      (Stmt.mk_exhale_expr ~loc ~spec_error
                         (Expr.alpha_renaming spec.spec_form renaming)))
            in
            let exhales =
              if takes || au.au_updated then exhales
              else
                [
                  Stmt.mk_cond ~loc (Some au.au_updated_flag)
                    (Stmt.mk_block_stmt ~loc exhales)
                    (Stmt.mk_block_stmt ~loc []);
                ]
            in
            let inhale_token =
              Stmt.mk_inhale_expr ~loc
                (Expr.mk_app ~loc ~typ:Type.perm (AUPred au.callable)
                   [ au.token; Expr.mk_tuple au.callable_args ])
            in
            exhales @ [ inhale_token ])
      in
      List.concat stmts
    in
    let exhale_frame =
      Stmt.mk_exhale_expr ~loc
        ~spec_error:
          [
            Stmt.mk_const_spec_error
              ( Error.Verification Error.Abortable_call,
                loc,
                "The resources held where the atomic update or invariant open around \
                 this atomic call was opened may not be restorable if the call aborts" );
            Stmt.mk_const_spec_error
              ( Error.RelatedLoc,
                opening_loc,
                "The resources held here may not be restorable if the call aborts" );
          ]
        (Expr.from_var_decl frame)
    in
    let+ abort = fresh_ghost_var "$abort" Type.bool in
    let abort_qi = QualIdent.from_ident abort.var_name in
    let branch =
      Stmt.mk_cond ~loc ~cond_if_assumes_false:true
        (Some (Expr.from_var_decl abort))
        (Stmt.mk_block_stmt ~loc
           (inhale_atomic_stmts @ refold_stmts @ fold_stmts @ abort_au_stmts
           @ [ exhale_frame; Stmt.mk_assume_expr ~loc (Expr.mk_bool false) ]))
        (Stmt.mk_block_stmt ~loc [])
    in
    ( exhale_stmts @ [ Stmt.mk_havoc ~loc ~is_init:true abort_qi; branch ],
      { completed with call_precond_given = true },
      state )

(* Whether an atomic call's ordinary post is exposed only after its atomic step, once the
   enclosing invariants and atomic updates may have closed. *)
let defers_ordinary_post (decl : Callable.call_decl) (state : atomicity_check) =
  Poly.(decl.call_decl_kind = Proc)
  && (not state.in_atomic_block)
  && (not (List.is_empty state.au_opened && List.is_empty state.invs_opened))
  && List.exists decl.call_decl_postcond ~f:(fun spec -> not spec.spec_atomic)

(* Like [abort_check], emit this obligation using ordinary ghost-code primitives.
   Only the atomic post may justify enclosing AU/invariant closure. The ordinary
   post is exposed afterwards, using the same input and return values. *)
let defer_ordinary_call_post ~loc (decl : Callable.call_decl) (call : Stmt.call_desc)
    (state : atomicity_check) :
    (Stmt.t list * atomicity_check, atomicity_check) Rewriter.t_ext =
  let open Rewriter.Syntax in
  if not (defers_ordinary_post decl state) then
    Rewriter.return ([ { Stmt.stmt_desc = Basic (Call call); stmt_loc = loc } ], state)
  else
    (* A trusted atomic block is itself one physical step, including its calls.
       Other scoped calls must not expose an ordinary post at that step. *)
    let fresh_var (formal : Type.var_decl) name ghost =
      let var =
        { formal with var_name = Ident.fresh loc name; var_ghost = ghost; var_loc = loc }
      in
      let+ () =
        Rewriter.introduce_symbol
          (Module.VarDef { var_decl = var; var_init = None; var_is_free = NotFree })
      in
      var
    in
    let omitted = Callable.omitted_formals decl call in
    let* omitted_vars =
      Rewriter.List.map omitted ~f:(fun formal ->
          fresh_var formal formal.var_name.ident_name true)
    in
    let call = completed_call decl call omitted omitted_vars in
    let args = Option.value_exn (Callable.complete_args decl call) in
    let* returns =
      Rewriter.List.map decl.call_decl_returns ~f:(fun formal ->
          fresh_var formal (formal.var_name.ident_name ^ "$ret") formal.var_ghost)
    in
    let renaming =
      List.fold2_exn
        (decl.call_decl_formals @ decl.call_decl_returns)
        (args @ List.map returns ~f:Expr.from_var_decl)
        ~init:(Map.empty (module QualIdent))
        ~f:(fun map formal value ->
          Map.set map ~key:(QualIdent.from_ident formal.var_name) ~data:value)
    in
    let* callee = Rewriter.resolve call.call_name in
    let bind =
      if List.is_empty omitted_vars then []
      else
        [
          Stmt.mk_bind ~loc
            (List.map omitted_vars ~f:(fun var -> QualIdent.from_ident var.var_name))
            (Stmt.mk_spec
               (Expr.mk_and
                  (List.map decl.call_decl_precond ~f:(fun spec ->
                       Expr.alpha_renaming spec.spec_form renaming))));
        ]
    in
    let* saved =
      Rewriter.List.map decl.call_decl_formals ~f:(fun formal ->
          fresh_var formal (formal.var_name.ident_name ^ "$post_arg") true)
    in
    let captures =
      List.map2_exn saved args ~f:(fun var value ->
          Stmt.mk_assign ~loc ~is_init:true [ QualIdent.from_ident var.var_name ] value)
    in
    let saved_renaming =
      List.fold2_exn decl.call_decl_formals saved ~init:renaming ~f:(fun map formal var ->
          Map.set map
            ~key:(QualIdent.from_ident formal.var_name)
            ~data:(Expr.from_var_decl var))
    in
    let exhales =
      if call.call_precond_given then []
      else
        List.mapi decl.call_decl_precond ~f:(fun i spec ->
            Stmt.mk_exhale_expr ~loc ?name:spec.spec_name ~spec_error:spec.spec_error
              ~spec_source:(callee, i)
              (Expr.alpha_renaming spec.spec_form renaming))
    in
    let posts atomic =
      List.filter_mapi decl.call_decl_postcond ~f:(fun i spec ->
          if Bool.equal spec.spec_atomic atomic then
            Some
              (Stmt.mk_inhale_expr ~loc
                 ~spec_source:(callee, List.length decl.call_decl_precond + i)
                 (Expr.alpha_renaming spec.spec_form saved_renaming))
          else None)
    in
    let* flag, _ = fresh_updated_flag ~loc "$ordinary_post_pending" in
    let flag_id =
      match flag with
      | App (Var qi, [], _) -> QualIdent.unqualify qi
      | _ -> Error.internal_error loc "expected an ordinary-post flag"
    in
    let flag_qi = QualIdent.from_ident flag_id in
    let release =
      Stmt.mk_cond ~loc (Some flag)
        (Stmt.mk_block_stmt ~loc
           (posts false @ [ Stmt.mk_assign ~loc [ flag_qi ] (Expr.mk_bool ~loc false) ]))
        (Stmt.mk_block_stmt ~loc [])
    in
    let assign =
      if List.is_empty call.call_lhs then []
      else
        [
          Stmt.mk_assign ~loc ~is_init:call.call_is_init call.call_lhs
            (Expr.mk_tuple
               (List.take returns (List.length call.call_lhs)
               |> List.map ~f:Expr.from_var_decl));
        ]
    in
    let havoc_returns =
      List.map returns ~f:(fun var ->
          Stmt.mk_havoc ~loc ~is_init:true (QualIdent.from_ident var.var_name))
    in
    Rewriter.return
      ( bind @ captures @ exhales @ havoc_returns @ posts true @ assign
        @ [ Stmt.mk_assign ~loc [ flag_qi ] (Expr.mk_bool ~loc true) ],
        {
          state with
          pending_ordinary_posts = state.pending_ordinary_posts @ [ (flag_id, release) ];
          ordinary_post_flags = flag_id :: state.ordinary_post_flags;
        } )

(* Returns the extra assert statements (reentrancy guard + membership proof)
   the caller must splice in immediately before the [Unfold] statement,
   together with the updated state. *)
let open_inv ~loc ~inv_resource_name
    (inv_name, inv_args, inv_identity_args, inv_snapshot, inv_updated_flag)
    atomicity_state : atomicity_check * Stmt.t list =
  let atomicity_state =
    require_separation ~loc
      [ Callable.invariant_mask_entry inv_name inv_args ]
      atomicity_state
  in
  (* Reentrancy guard: this instance must be disjoint from every instance of
     the same declaration already open -- not decidable by name alone, since
     multiple instances of one declaration can be open simultaneously. *)
  let same_name_open =
    List.filter atomicity_state.invs_opened ~f:(fun inv ->
        QualIdent.equal inv.inv_name inv_name)
  in
  let reentrancy_asserts =
    List.map same_name_open ~f:(fun inv ->
        match disjointness_condition ~loc inv_identity_args inv with
        | Error () ->
            Error.verification_error ~code:Error.Mask loc
              (Printf.sprintf
                 !"Invariant %{Ident} is already open"
                 (inv_name |> QualIdent.unqualify))
        | Ok cond ->
            let spec_error =
              let error =
                ( Error.Verification Error.Mask,
                  loc,
                  Printf.sprintf
                    !"Cannot unfold %{Ident}: this instance may be the same as one \
                      already open (arguments identifying the two instances are not \
                      provably distinct)"
                    (inv_name |> QualIdent.unqualify) )
              in
              [ Stmt.mk_const_spec_error error ]
            in
            Stmt.mk_assert_expr ~loc ~spec_error cond)
  in

  (* Opening removes only the exact identity from effective availability. *)
  let target_args = inv_identity_args in
  let candidates =
    List.filter_map atomicity_state.mask ~f:(fun (head, args) ->
        match head with
        | Callable.MaskHead.Invariant ancestor ->
            Option.bind
              (project_arguments atomicity_state ~descendant:inv_name ~ancestor
                 target_args) ~f:(fun target ->
                membership_conditions ~loc ~candidate:args ~target)
        | Dependencies _ -> None)
    @ List.filter_map atomicity_state.exact_mask ~f:(fun (head, args) ->
        if
          Callable.equal_mask_head head (Callable.MaskHead.Invariant inv_name)
          && List.length args = List.length inv_identity_args
        then membership_conditions ~loc ~candidate:args ~target:inv_identity_args
        else None)
  in
  let membership_conds =
    match List.find candidates ~f:List.is_empty with
    | Some conditions -> conditions
    | None ->
        begin match candidates with
        | [] ->
            Error.verification_error ~code:Error.Mask loc
              (Printf.sprintf
                 !"Invariant %{Ident} is not in the current mask"
                 (inv_name |> QualIdent.unqualify))
        | conditions :: _ -> conditions
        end
  in
  let membership_asserts =
    List.map membership_conds ~f:(fun cond ->
        let spec_error =
          let error =
            ( Error.Verification Error.Mask,
              loc,
              Printf.sprintf
                !"Cannot unfold %{Ident}: the available mask entry's arguments are not \
                  provably equal to this instance's"
                (inv_name |> QualIdent.unqualify) )
          in
          [ Stmt.mk_const_spec_error error ]
        in
        Stmt.mk_assert_expr ~loc ~spec_error cond)
  in

  ( {
      atomicity_state with
      invs_opened =
        {
          inv_name;
          inv_resource_name;
          inv_args;
          inv_identity_args;
          inv_loc = loc;
          inv_snapshot;
          inv_updated = false;
          inv_updated_flag;
        }
        :: atomicity_state.invs_opened;
    },
    reentrancy_asserts @ membership_asserts )

(* A call requires its whole region to exclude every exact open identity.
   Projection compares ancestor keys against the opening's immutable snapshot. *)
let call_reentrancy_asserts ~loc (atomicity_state : atomicity_check)
    (required : Callable.mask) : Stmt.t list =
  let required =
    List.filter required ~f:(fun (head, _) -> Callable.is_invariant_head head)
  in
  List.concat_map required ~f:(fun (head, args) ->
      let qi = Callable.invariant_mask_name ~loc head in
      let open_descendants =
        List.filter_map atomicity_state.invs_opened ~f:(fun inv ->
            if QualIdent.equal inv.inv_name qi then
              Some (inv, List.init (List.length inv.inv_identity_args) ~f:Fn.id)
            else
              Option.map
                (NamespaceRegions.projection
                   atomicity_state.namespace_draft.NamespaceInference.regions
                   ~descendant:inv.inv_name ~ancestor:qi) ~f:(fun positions ->
                  (inv, positions)))
      in
      (* [args] may be a coarse prefix (e.g. a truncated implicit); an empty
         or matching prefix is rejected as possibly the same instance. *)
      (* The instance must be folded before the call, as before a return: report it as
         a missing fold, pointing back at the [unfold]. *)
      List.map open_descendants ~f:(fun (inv, positions) ->
          let unfolded =
            ( Error.RelatedLoc,
              inv.inv_loc,
              Printf.sprintf "%s was unfolded here" (inv_to_string inv) )
          in
          match disjointness_condition ~loc ~positions args inv with
          | Error () ->
              Error.fail_with
                [
                  ( Error.Verification Error.Unclosed,
                    loc,
                    Printf.sprintf "Missing fold for unfolded invariant %s"
                      (inv_to_string inv) );
                  unfolded;
                ]
          | Ok cond ->
              let spec_error =
                let error =
                  ( Error.Verification Error.Unclosed,
                    loc,
                    Printf.sprintf
                      "Missing fold for unfolded invariant %s, which the callee may need \
                       (the arguments identifying the two instances are not provably \
                       distinct)"
                      (inv_to_string inv) )
                in
                [ Stmt.mk_const_spec_error error; Stmt.mk_const_spec_error unfolded ]
              in
              Stmt.mk_assert_expr ~loc ~spec_error cond))

(* Restoration discharges its opening. Allocation supplies candidates whose use
   is checked against inherited exposure. *)
let close_inv ~(inv_name : QualIdent.t) ~(inv_args : Expr.t list)
    (matching_open_inv : invs option) atomicity_state : atomicity_check =
  match matching_open_inv with
  | None ->
      let grant = Callable.invariant_mask_entry inv_name inv_args in
      grant_credit atomicity_state ~exact:[ grant ] ~regions:[ grant ]
  | Some inv ->
      let invs_opened =
        list_remove_first atomicity_state.invs_opened ~f:(fun i ->
            QualIdent.equal i.inv_name inv.inv_name
            && List.equal Expr.alpha_equal i.inv_args inv.inv_args)
      in
      if List.is_empty invs_opened && List.is_empty atomicity_state.au_opened then
        {
          atomicity_state with
          invs_opened;
          atomic_step_taken = false;
          pred_steps = [];
          openings = [];
        }
      else { atomicity_state with invs_opened }

let open_au (au : au_token) atomicity_state : atomicity_check =
  if not (List.is_empty atomicity_state.au_opened) then
    (* A second AU would grant another precondition without an independent
       mask-shrink. Close the current update before opening another. *)
    Error.verification_error ~code:Error.Atomic_update au.au_loc
      (Printf.sprintf
         !"Cannot open atomic token %{String} while another atomic update is still open; \
           commit or abort it first"
         (Expr.to_source_string au.source_token))
  else { atomicity_state with au_opened = [ au ] }

let close_au atomicity_state : atomicity_check =
  if List.is_empty atomicity_state.invs_opened then
    {
      atomicity_state with
      au_opened = [];
      atomic_step_taken = false;
      pred_steps = [];
      openings = [];
    }
  else { atomicity_state with au_opened = [] }

let freeze_au_values ~loc ~name values =
  let open Rewriter.Syntax in
  let value = Expr.mk_tuple ~loc values in
  match values with
  | [] -> Rewriter.return (value, [])
  | _ :: _ ->
      let decl =
        Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc name) (Expr.to_type value)
      in
      let+ () =
        Rewriter.introduce_symbol
          (Module.VarDef { var_decl = decl; var_init = None; var_is_free = NotFree })
      in
      let snapshot = Expr.from_var_decl decl in
      ( snapshot,
        [ Stmt.mk_assign ~loc ~is_init:true [ Expr.to_qual_ident snapshot ] value ] )

(* Whether [stmt] cannot take a resource that closing an open invariant needs, nor
   replace one by a weaker one. A call is classified where it is checked. *)
let keeps_closable (stmt : Stmt.t) : bool =
  match stmt.stmt_desc with
  | Basic
      ( VarDef _ | New _ | Assign _ | Bind _ | Havoc _ | FieldRead _ | Return _ | Call _
      | Reveal _ | Snapshot _ ) ->
      true
  | Basic (Spec ((Exhale | Cut _), _)) -> false
  | Basic (Spec ((Assume | Assert | Inhale), _)) -> true
  | Basic (Use { use_kind = Unfold; _ }) -> true
  | Basic (AUAction { auaction_kind = BindAU _ | OpenAU _; _ }) -> true
  | Basic (Use { use_kind = Fold; _ } | AUAction _ | Fpu _ | FieldWrite _ | BasicStmtExt _)
  | StmtExt _ ->
      false
  | Block _ | Cond _ | Loop _ -> true

let rewrite_au_cmnds (stmt : Stmt.t) : (Stmt.t, atomicity_check) Rewriter.t_ext =
  let open Rewriter.Syntax in
  (* Every open instance is marked updated before a statement that may make it less
     closable (see [keeps_closable]). *)
  let rec rewrite_au_cmnds (stmt : Stmt.t) : (Stmt.t, atomicity_check) Rewriter.t_ext =
    let loc = stmt.stmt_loc in
    let* atomicity_state = Rewriter.current_user_state in
    let atomicity_state, update_flag_stmts =
      if keeps_closable stmt then (atomicity_state, [])
      else mark_ghost_update ~loc atomicity_state
    in
    let* () = Rewriter.set_user_state atomicity_state in
    let* stmt = rewrite_au_cmnd stmt in
    let* state = Rewriter.current_user_state in
    let release =
      if List.is_empty state.au_opened && List.is_empty state.invs_opened then
        state.pending_ordinary_posts
      else []
    in
    let+ () =
      if List.is_empty release then Rewriter.return ()
      else Rewriter.set_user_state { state with pending_ordinary_posts = [] }
    in
    let release_stmts = List.map release ~f:snd in
    match update_flag_stmts @ release_stmts with
    | [] -> stmt
    | suffix -> Stmt.mk_block_stmt ~loc (stmt :: suffix)
  and rewrite_au_cmnd (stmt : Stmt.t) : (Stmt.t, atomicity_check) Rewriter.t_ext =
    let* is_ghost_scope = Rewriter.is_ghost_scope in
    let* curr_callable_name = Rewriter.current_scope_id in

    let callable_info call_ident =
      let* symbol = Rewriter.find call_ident in
      let+ callable = Rewriter.Symbol.reify_callable_decl symbol in

      let concrete_args, implicit_args = Callable.au_formals callable in
      (callable, concrete_args, implicit_args)
    in

    let* () =
      Rewriter.Logs.debug (fun printers m ->
          m "Elaboration.rewrite_au_cmnds: curr_callable_name: %a; stmt=%a" QualIdent.pr
            curr_callable_name printers.pr_stmt stmt)
    in

    let loc = stmt.stmt_loc in

    let* atomicity_state = Rewriter.current_user_state in

    (* Assigned-variable-drops mask entries mentioning them; see
       [drop_mask_entries_mentioning]'s doc comment. The arguments are the
       (possibly ghost) variables this statement writes to. *)
    let drop_stale_idents ~(idents : Ident.t list) (state : atomicity_check) :
        atomicity_check =
      let assigned = Set.of_list (module Ident) idents in
      let mentions_assigned pred =
        List.exists (pred_instance pred :: List.map pred.pred_witnesses ~f:snd)
          ~f:(fun arg -> not (Set.is_empty (Set.inter (Expr.local_vars arg) assigned)))
      in
      {
        state with
        mask = drop_mask_entries_mentioning assigned state.mask;
        exact_mask = drop_mask_entries_mentioning assigned state.exact_mask;
        exact_candidates = drop_mask_entries_mentioning assigned state.exact_candidates;
        region_candidates = drop_mask_entries_mentioning assigned state.region_candidates;
        conditional_candidates =
          List.filter_map state.conditional_candidates ~f:(fun grant ->
              let grants =
                drop_mask_entries_mentioning assigned grant.NamespaceContract.grants
              in
              (* Cases are about the values the call returned. *)
              let current =
                List.for_all grant.cases ~f:(fun case ->
                    Set.is_empty (Set.inter (Expr.local_vars case) assigned))
              in
              Option.some_if
                ((not (List.is_empty grants)) && current)
                { grant with grants });
        pred_steps =
          List.filter state.pred_steps ~f:(fun pred -> not (mentions_assigned pred));
      }
    in
    let drop_stale ~(qis : QualIdent.t list) (state : atomicity_check) : atomicity_check =
      drop_stale_idents ~idents:(List.map qis ~f:QualIdent.unqualify) state
    in

    let* atomicity_state =
      let* ext_hooks = Rewriter.current_ext_hooks in
      match vars_written ~ext_hooks stmt with
      | [] -> Rewriter.return atomicity_state
      | written ->
          let written = Set.of_list (module Ident) written in
          let state =
            {
              atomicity_state with
              openings =
                List.map atomicity_state.openings ~f:(fun opening ->
                    { opening with since = Set.union opening.since written });
            }
          in
          let+ () = Rewriter.set_user_state state in
          state
    in

    match stmt.stmt_desc with
    | Basic (New new_desc) ->
        let* new_lhs =
          let* symbol = Rewriter.find new_desc.new_lhs in
          match Rewriter.Symbol.orig_symbol symbol with
          | VarDef v -> Rewriter.return v
          | _ -> Error.internal_error stmt.stmt_loc "expected a var_def"
        in

        let atomicity_state = drop_stale ~qis:[ new_desc.new_lhs ] atomicity_state in
        if new_lhs.var_decl.var_ghost then
          let* _ = Rewriter.set_user_state atomicity_state in
          Rewriter.return stmt
        else
          let atomicity_state = take_atomic_step ~loc atomicity_state in
          let* _ = Rewriter.set_user_state atomicity_state in
          Rewriter.return stmt
    | Basic (Assign assign_desc) ->
        let atomicity_state = drop_stale ~qis:assign_desc.assign_lhs atomicity_state in
        let* _ = Rewriter.set_user_state atomicity_state in
        Rewriter.return stmt
    | Basic (Bind bind_desc) ->
        let atomicity_state = drop_stale ~qis:bind_desc.bind_lhs atomicity_state in
        let* _ = Rewriter.set_user_state atomicity_state in
        Rewriter.return stmt
    | Basic (FieldRead field_read_desc) -> (
        let* symbol = Rewriter.find field_read_desc.field_read_lhs in
        let atomicity_state =
          drop_stale ~qis:[ field_read_desc.field_read_lhs ] atomicity_state
        in
        match Rewriter.Symbol.orig_symbol symbol with
        | VarDef v ->
            if v.var_decl.var_ghost then
              let* _ = Rewriter.set_user_state atomicity_state in
              Rewriter.return stmt
            else
              let atomicity_state = take_atomic_step ~loc atomicity_state in
              let* _ = Rewriter.set_user_state atomicity_state in
              Rewriter.return stmt
        | _ -> Error.internal_error stmt.stmt_loc "expected a var_def")
    | Basic (FieldWrite field_write_desc) -> (
        let* symbol = Rewriter.find field_write_desc.field_write_field in
        match Rewriter.Symbol.orig_symbol symbol with
        | FieldDef fld ->
            if fld.field_is_ghost then Rewriter.return stmt
            else
              let atomicity_state = take_atomic_step ~loc atomicity_state in
              let* _ = Rewriter.set_user_state atomicity_state in
              Rewriter.return stmt
        | _ -> Error.internal_error stmt.stmt_loc "expected a field_def")
    | Basic (Fpu _) -> Rewriter.return stmt
    | Basic (Havoc hvc) ->
        let atomicity_state = drop_stale ~qis:[ hvc.havoc_var ] atomicity_state in
        let* _ = Rewriter.set_user_state atomicity_state in
        Rewriter.return stmt
    | Basic (Call call_desc) ->
        let* symbol = Rewriter.find call_desc.call_name in
        let* call_decl =
          match Rewriter.Symbol.orig_symbol symbol with
          | CallDef _ -> Rewriter.Symbol.reify_callable_decl symbol
          | _ -> Error.internal_error stmt.stmt_loc "expected a call_def"
        in

        (* The callee's mask entries are expressed in terms of its own
           formals; substitute the actual call arguments before comparing
           against the caller's (locals-relative) mask.

           Substitution is only attempted when the callee's mask actually
           has a non-empty (fine-grained) entry; the common case is every
           entry being the coarse [], which needs none. What an omitted
           implicit argument leaves unresolved, [unify_omitted_implicit_mask]
           pins or coarsens, so it surfaces as an ordinary mask-availability
           check. *)
        let* callee_mask, grants, exact_grants, guarded_grants, atomicity_state =
          let draft = atomicity_state.namespace_draft in
          let* summary = NamespaceInference.find_callable draft call_desc.call_name in
          let summary =
            match summary with
            | Some summary -> summary
            | None ->
                Error.internal_error loc "Missing draft namespace summary for callee"
          in
          let+ callee = Rewriter.resolve call_desc.call_name in
          (* Entering a loop: it may only open what is available here. Entries no
                 invariant of the current mask could cover are dropped; the rest are
                 checked below as for any call. *)
          let requires, loop_masks =
            if
              call_decl.call_decl_is_loop
              && not (QualIdent.equal callee atomicity_state.scope)
            then
              let available =
                List.filter summary.requires ~f:(fun (head, _) ->
                    List.exists
                      (atomicity_state.mask @ atomicity_state.region_candidates
                      @ List.concat_map atomicity_state.conditional_candidates
                          ~f:(fun grant -> grant.NamespaceContract.grants))
                      ~f:(fun (candidate, _) ->
                        within_head atomicity_state head ~ancestor:candidate))
              in
              (available, (callee, available) :: atomicity_state.loop_masks)
            else (summary.requires, atomicity_state.loop_masks)
          in
          ( requires,
            summary.grants,
            summary.exact_grants,
            summary.guarded_grants,
            {
              atomicity_state with
              separation = union_separation atomicity_state.separation summary.separation;
              callees = Set.add atomicity_state.callees callee;
              loop_masks;
            } )
        in
        let needs_substitution =
          List.exists callee_mask ~f:(fun (_, args) -> not (List.is_empty args))
        in
        (* The call from here on has the implicit arguments pinned from the mask. *)
        let* required_at_call_site, call_desc, bind_stmts =
          if not needs_substitution then Rewriter.return (callee_mask, call_desc, [])
          else
            unify_omitted_implicit_mask ~loc ~ambient_mask:atomicity_state.mask ~call_decl
              ~call:call_desc callee_mask
        in
        let stmt = { stmt with stmt_desc = Basic (Call call_desc) } in
        let* atomicity_state =
          certify_grants ~loc ~exact:false required_at_call_site atomicity_state
        in
        let atomicity_state, grant_case_asserts = case_asserts ~loc atomicity_state in
        (* Calls require subtree authority; exact allocation credits cannot cover
           their footprints. Unresolved key equalities become ground assertions. *)
        let* required_with_arity =
          Rewriter.List.map required_at_call_site ~f:(fun (head, args) ->
              let qi = Callable.mask_head_name head in
              let+ n_identity = identity_arity qi ~default:(List.length args) in
              (head, args, n_identity))
        in
        (* How the error names a requirement: a mask member, or an invariant. *)
        let* required_kinds =
          Rewriter.List.map required_at_call_site ~f:(fun (head, _) ->
              let qi = Callable.mask_head_name head in
              let+ found = Rewriter.resolve_and_find_opt ~read_only:true qi in
              match
                Option.map found ~f:(fun (_, symbol) ->
                    Rewriter.Symbol.orig_symbol symbol)
              with
              | Some (Module.MaskDef _) -> (qi, "mask")
              | _ -> (qi, "invariant"))
        in
        let availability_asserts =
          List.filter_map required_with_arity
            ~f:(fun (required_head, target_args, n_identity) ->
              let qi = Callable.mask_head_name required_head in
              (* A complete identity excludes any trailing agreement payload. *)
              let covering_conditions cand_args target_args =
                let k = List.length target_args in
                let cand_args =
                  if k >= n_identity then List.take cand_args k else cand_args
                in
                membership_conditions ~loc ~candidate:cand_args ~target:target_args
              in
              let candidates =
                List.filter_map atomicity_state.mask ~f:(fun (head, cand_args) ->
                    if Callable.equal_mask_head head required_head then
                      covering_conditions cand_args target_args
                    else
                      match (head, required_head) with
                      | Callable.MaskHead.Invariant ancestor, Invariant descendant ->
                          Option.bind
                            (project_arguments atomicity_state ~descendant ~ancestor
                               target_args) ~f:(fun target ->
                              membership_conditions ~loc ~candidate:cand_args ~target)
                      | _ -> None)
              in
              if List.exists candidates ~f:List.is_empty then None
              else
                let disjuncts = List.map candidates ~f:(Expr.mk_and ~loc) in
                let cond = Expr.mk_or ~loc disjuncts in
                let call_id = call_desc.call_name |> QualIdent.unqualify in
                let error =
                  ( Error.Verification Error.Mask,
                    loc,
                    Printf.sprintf
                      !"Cannot call %{Ident}. The %s %{Ident} required by %{Ident} is \
                        not available in the current mask"
                      call_id
                      (Option.value ~default:"invariant"
                         (List.Assoc.find required_kinds qi ~equal:QualIdent.equal))
                      (qi |> QualIdent.unqualify) call_id )
                in
                Some
                  (Stmt.mk_assert_expr ~loc
                     ~spec_error:[ Stmt.mk_const_spec_error error ]
                     cond))
        in
        let availability_asserts =
          bind_stmts @ grant_case_asserts @ availability_asserts
        in
        let atomicity_state =
          require_separation ~loc required_at_call_site atomicity_state
        in
        let reentrancy_asserts =
          call_reentrancy_asserts ~loc atomicity_state required_at_call_site
        in
        let* is_call_lhs_ghost =
          Rewriter.List.for_all call_desc.call_lhs ~f:(fun qual_iden ->
              let* symbol = Rewriter.find qual_iden in
              match Rewriter.Symbol.orig_symbol symbol with
              | VarDef v -> Rewriter.return v.var_decl.var_ghost
              | _ -> Error.internal_error stmt.stmt_loc "expected a var_def")
        in

        (* Drop any existing entry that mentions one of this call's own
           lhs-bound variables *before* computing grants-set credit below
           -- the call is about to overwrite those variables, so any
           pre-existing mask entry mentioning them is now stale (see
           [drop_mask_entries_mentioning]), while any *new* grants-set
           entry computed below legitimately describes their post-call
           value and must not be dropped by this same step. *)
        let atomicity_state = drop_stale ~qis:call_desc.call_lhs atomicity_state in

        (* The callee's grants give this caller credit as a local [fold] would, for
           lemmas as for procedures. They are instantiated through the call's arguments
           and its results, since a grant may name either. *)
        let deferred =
          call_desc.call_is_spawn
          || Callable.is_atomic call_decl
             && (not (Callable.is_physical_atomic call_decl))
             && defers_ordinary_post call_decl atomicity_state
        in
        let retain mask = if deferred then [] else mask in
        let instantiate = instantiate_grants call_decl call_desc in
        let atomicity_state =
          grant_credit atomicity_state
            ~exact:(instantiate (retain exact_grants))
            ~regions:(instantiate (retain grants))
        in
        let conditional =
          if deferred then []
          else
            List.filter_map guarded_grants ~f:(fun profile ->
                let grants = instantiate profile.NamespaceContract.grants in
                let grants = List.filter grants ~f:(complete_grant atomicity_state) in
                Option.bind (instantiate_cases call_decl call_desc profile.cases)
                  ~f:(fun cases ->
                    Option.some_if
                      (not (List.is_empty grants))
                      NamespaceContract.
                        {
                          grants;
                          cases;
                          conditions =
                            List.map profile.conditions ~f:(fun condition ->
                                {
                                  condition with
                                  left =
                                    List.map condition.left ~f:(fun (head, _) ->
                                        (head, []));
                                  right =
                                    List.map condition.right ~f:(fun (head, _) ->
                                        (head, []));
                                  instances = None;
                                });
                        }))
        in
        let atomicity_state =
          {
            atomicity_state with
            conditional_candidates = conditional @ atomicity_state.conditional_candidates;
          }
        in

        if Callable.is_physical_atomic call_decl && not call_desc.call_is_spawn then
          let atomicity_state = take_atomic_step ~loc atomicity_state in
          let* _ = Rewriter.set_user_state atomicity_state in
          Rewriter.return
            (Stmt.mk_block_stmt ~loc
               (availability_asserts @ reentrancy_asserts @ [ stmt ]))
        else if
          Poly.(call_decl.call_decl_kind = Lemma)
          || Poly.(call_decl.call_decl_kind = Func)
             && is_call_lhs_ghost
             && not (List.is_empty call_desc.call_lhs)
        then
          let atomicity_state, flag_stmts = mark_ghost_update ~loc atomicity_state in
          let* _ = Rewriter.set_user_state atomicity_state in
          Rewriter.return
            (Stmt.mk_block_stmt ~loc
               (availability_asserts @ reentrancy_asserts @ [ stmt ] @ flag_stmts))
        else if Callable.is_atomic call_decl && not call_desc.call_is_spawn then
          let* abort_stmts, call_desc, atomicity_state =
            abort_check ~loc call_decl call_desc atomicity_state
          in
          let* call_stmts, atomicity_state =
            defer_ordinary_call_post ~loc call_decl call_desc atomicity_state
          in
          let atomicity_state = take_atomic_step ~loc atomicity_state in
          let* _ = Rewriter.set_user_state atomicity_state in
          Rewriter.return
            (Stmt.mk_block_stmt ~loc
               (availability_asserts @ reentrancy_asserts @ abort_stmts @ call_stmts))
        else
          let atomicity_state, flag_stmts =
            (if
               Callable.is_atomic call_decl && not (Callable.is_physical_atomic call_decl)
             then take_atomic_step ~loc atomicity_state
             else take_non_atomic_step ~loc atomicity_state)
            |> mark_ghost_update ~loc
          in
          let* _ = Rewriter.set_user_state atomicity_state in
          Rewriter.return
            (Stmt.mk_block_stmt ~loc
               (availability_asserts @ reentrancy_asserts @ [ stmt ] @ flag_stmts))
    | Basic (BasicStmtExt (stmt_ext, args)) ->
        let* ext_hooks = Rewriter.current_ext_hooks in
        let atomicity_state =
          drop_stale_idents
            ~idents:(ext_hooks.basic_stmt_ext_local_vars_modified stmt_ext args)
            atomicity_state
        in
        let atomicity_state =
          take_ext_step ~loc (ext_hooks.stmt_ext_atomicity stmt_ext) atomicity_state
        in
        let* _ = Rewriter.set_user_state atomicity_state in
        Rewriter.return stmt
    | Basic (Spec (Cut { retire = true }, _))
      when not
             (List.is_empty atomicity_state.au_opened
             && List.is_empty atomicity_state.invs_opened) ->
        (* The frames that closing them restores predate the cut. *)
        Error.verification_error ~code:Error.Atomicity loc
          "A cut cannot be made while an invariant or atomic update is open"
    | Basic (Spec (Cut { retire = false }, _)) ->
        (* A proof for each instance at once opens no invariant: it would open it once
           per instance. *)
        let* _ =
          Rewriter.set_user_state
            {
              atomicity_state with
              mask = [];
              exact_mask = [];
              exact_candidates = [];
              region_candidates = [];
              conditional_candidates = [];
            }
        in
        Rewriter.return stmt
    | Basic (Return return_expr) ->
        (* Returning leaves the body: nothing may be open, as at its end. *)
        if
          not
            (List.is_empty atomicity_state.au_opened
            && List.is_empty atomicity_state.invs_opened)
        then unclosed_error ~body_loc:stmt.stmt_loc atomicity_state;
        let atomicity_state = take_atomic_step ~loc atomicity_state in
        let* _ = Rewriter.set_user_state atomicity_state in
        Rewriter.return stmt
    | Basic (Use use_desc) -> (
        let* use_name, symbol = Rewriter.resolve_and_find use_desc.use_name in
        let* invariant_name =
          NamespaceEntailment.canonical_name ~physical:true use_name
        in
        let invariant_name =
          Option.value
            (NamespaceRegions.canonical_name
               atomicity_state.namespace_draft.entailment.regions invariant_name)
            ~default:invariant_name
        in
        let use_desc = { use_desc with use_name } in
        let stmt = { stmt with stmt_desc = Basic (Use use_desc) } in
        let bound =
          match use_desc.use_kind with
          | Fold -> []
          | Unfold -> List.map use_desc.use_witnesses_or_binds ~f:fst
        in
        let () =
          if
            (match Rewriter.Symbol.orig_symbol symbol with
              | Module.CallDef { call_decl = { call_decl_kind = Invariant; _ }; _ } ->
                  true
              | _ -> false)
            && List.exists use_desc.use_args ~f:(fun argument ->
                List.exists bound ~f:(Set.mem (Expr.local_vars argument)))
          then
            Error.type_error loc
              "An invariant unfold cannot overwrite a parameter of its region identity"
        in
        let atomicity_state = drop_stale_idents ~idents:bound atomicity_state in
        let* () = Rewriter.set_user_state atomicity_state in
        match Rewriter.Symbol.orig_symbol symbol with
        | CallDef _ -> (
            let* decl = Rewriter.Symbol.reify_callable_decl symbol in
            match decl.call_decl_kind with
            | Pred ->
                let tracking =
                  not
                    (List.is_empty atomicity_state.au_opened
                    && List.is_empty atomicity_state.invs_opened)
                in
                let step =
                  {
                    pred_kind = use_desc.use_kind;
                    pred_quantifier = use_desc.use_quantifier;
                    pred_name = use_desc.use_name;
                    pred_args = use_desc.use_args;
                    pred_witnesses = [];
                    pred_loc = loc;
                  }
                in
                (* A step undoes the latest opposite step on the same instance; otherwise,
                   while something is open, it is recorded. *)
                let opposite =
                  list_find_remove_first atomicity_state.pred_steps ~f:(fun pred ->
                      (not (Poly.equal pred.pred_kind step.pred_kind))
                      && Expr.alpha_equal (pred_instance pred) (pred_instance step))
                in
                let* pred_steps =
                  match opposite with
                  | Some pred_steps -> Rewriter.return (Some pred_steps)
                  | None when not tracking -> Rewriter.return None
                  | None ->
                      let+ pred_witnesses =
                        match use_desc.use_kind with
                        | Fold -> Rewriter.return []
                        | Unfold ->
                            Rewriter.List.map use_desc.use_witnesses_or_binds
                              ~f:(fun (local, exist) ->
                                let+ local_decl =
                                  let* symbol =
                                    Rewriter.find (QualIdent.from_ident local)
                                  in
                                  Rewriter.Symbol.reify_var_decl symbol
                                in
                                (Expr.to_ident exist, Expr.from_var_decl local_decl))
                      in
                      Some ({ step with pred_witnesses } :: atomicity_state.pred_steps)
                in
                let* _ =
                  match pred_steps with
                  | None -> Rewriter.return ()
                  | Some pred_steps ->
                      Rewriter.set_user_state { atomicity_state with pred_steps }
                in
                Rewriter.return stmt
            | Invariant -> (
                let all_params = decl.call_decl_formals @ decl.call_decl_returns in
                match use_desc.use_kind with
                | Unfold ->
                    (* Implicit arguments left out here are bound to fresh
                       ghost variables, so that the snapshot covers them. *)
                    let omitted = List.drop all_params (List.length use_desc.use_args) in
                    let* omitted_vars =
                      Rewriter.List.map omitted ~f:(fun vd ->
                          let var_decl =
                            Type.mk_var_decl ~ghost:true ~loc
                              (Ident.fresh loc vd.Type.var_name.ident_name)
                              vd.var_type
                          in
                          let+ () =
                            Rewriter.introduce_symbol
                              (Module.VarDef
                                 { var_decl; var_init = None; var_is_free = NotFree })
                          in
                          var_decl)
                    in
                    let full_args =
                      use_desc.use_args @ List.map omitted_vars ~f:Expr.from_var_decl
                    in
                    let bind_stmts =
                      match omitted_vars with
                      | [] -> []
                      | _ :: _ ->
                          let spec_error =
                            let error =
                              ( Error.Verification Error.Unfold,
                                loc,
                                "Failed to unfold predicate. The predicate may not hold \
                                 at this point" )
                            in
                            [ Stmt.mk_const_spec_error error ]
                          in
                          [
                            Stmt.mk_bind ~loc
                              (List.map omitted_vars ~f:(fun vd ->
                                   QualIdent.from_ident vd.var_name))
                              (Stmt.mk_spec ~spec_error
                                 (Expr.mk_app ~loc ~typ:Type.perm
                                    (Expr.Var use_desc.use_name) full_args));
                          ]
                    in
                    (* See [invs.inv_snapshot]. Skip for 0-arity invariants
                       (e.g. [inv inv1() { ... }]): only one instance is
                       possible, so there's no identity to freeze. *)
                    let* snap_expr, snap_stmts =
                      match full_args with
                      | [] -> Rewriter.return (Expr.mk_bool ~loc true, [])
                      | _ :: _ ->
                          let snap_ident =
                            Ident.fresh loc
                              ("$inv_snapshot_"
                              ^ Ident.to_string (QualIdent.unqualify use_desc.use_name))
                          in
                          let snap_type =
                            Type.mk_prod loc (List.map full_args ~f:Expr.to_type)
                          in
                          let snap_var_decl =
                            Type.mk_var_decl ~ghost:true ~loc snap_ident snap_type
                          in
                          let+ () =
                            Rewriter.introduce_symbol
                              (Module.VarDef
                                 {
                                   var_decl = snap_var_decl;
                                   var_init = None;
                                   var_is_free = NotFree;
                                 })
                          in
                          let snap_expr =
                            Expr.mk_var ~typ:snap_type (QualIdent.from_ident snap_ident)
                          in
                          let snap_assign_stmt =
                            Stmt.mk_assign ~loc ~is_init:true
                              [ QualIdent.from_ident snap_ident ]
                              (Expr.mk_tuple ~loc full_args)
                          in
                          (snap_expr, [ snap_assign_stmt ])
                    in
                    let* flag, flag_init =
                      fresh_updated_flag ~loc
                        ("$inv_updated_"
                        ^ Ident.to_string (QualIdent.unqualify use_desc.use_name))
                    in
                    let flag_stmts = [ flag_init ] in
                    let* atomicity_state, marker_stmts =
                      open_outermost ~loc
                        ~written:
                          (List.map omitted_vars ~f:(fun vd -> vd.Type.var_name)
                          @ List.map use_desc.use_witnesses_or_binds ~f:fst)
                        atomicity_state
                    in
                    let* atomicity_state =
                      certify_grants ~loc ~exact:true
                        [
                          Callable.invariant_mask_entry invariant_name
                            (List.take full_args (List.length decl.call_decl_formals));
                        ]
                        atomicity_state
                    in
                    let atomicity_state, grant_case_asserts =
                      case_asserts ~loc atomicity_state
                    in
                    let atomicity_state, open_asserts =
                      open_inv ~loc ~inv_resource_name:use_desc.use_name
                        ( invariant_name,
                          use_desc.use_args,
                          List.take full_args (List.length decl.call_decl_formals),
                          snap_expr,
                          flag )
                        atomicity_state
                    in
                    let* _ = Rewriter.set_user_state atomicity_state in
                    let stmt =
                      {
                        stmt with
                        stmt_desc = Basic (Use { use_desc with use_args = full_args });
                      }
                    in
                    (* The snapshot follows the unfold, which lowering then knows it
                       copies the instance's arguments. *)
                    Rewriter.return
                      (Stmt.mk_block_stmt ~loc
                         (marker_stmts @ bind_stmts @ grant_case_asserts @ open_asserts
                        @ flag_stmts @ [ stmt ] @ snap_stmts))
                | Fold -> (
                    (* Multiple instances of the same declaration can be open
                       at once, so this needs to identify which one; see
                       [find_matching_open_inv]. Present means this fold
                       closes it and must match its snapshot; absent means
                       this is a fresh allocation. *)
                    let matching_open_inv =
                      find_matching_open_inv atomicity_state invariant_name
                        use_desc.use_args
                    in
                    let atomicity_state =
                      let inv_args =
                        List.take use_desc.use_args (List.length decl.call_decl_formals)
                      in
                      close_inv ~inv_name:invariant_name ~inv_args matching_open_inv
                        atomicity_state
                    in
                    let* _ = Rewriter.set_user_state atomicity_state in
                    match (matching_open_inv, all_params) with
                    | None, _ | _, [] ->
                        (* Fresh allocation, or 0-arity (no snapshot exists). *)
                        Rewriter.return stmt
                    | Some inv, _ :: _ ->
                        (* Implicit arguments left out here are restored from
                           the snapshot: closing must not change them. *)
                        let n_written = List.length use_desc.use_args in
                        let full_args =
                          use_desc.use_args
                          @ List.mapi (List.drop all_params n_written) ~f:(fun i _ ->
                              Expr.mk_tuple_lookup ~loc inv.inv_snapshot (n_written + i))
                        in
                        let spec_error =
                          let inv_id = use_desc.use_name |> QualIdent.unqualify in
                          let msg =
                            if List.is_empty decl.call_decl_returns then
                              Printf.sprintf
                                !"Cannot fold %{Ident}: its arguments no longer match \
                                  the instance that was opened by the corresponding \
                                  unfold (a variable used to identify the instance may \
                                  have been reassigned in between)"
                                inv_id
                            else
                              Printf.sprintf
                                !"Cannot fold %{Ident}: its arguments may differ from \
                                  those of the instance opened by the corresponding \
                                  unfold. Either a variable used as an argument was \
                                  reassigned in between, or an implicit argument \
                                  changed, which an invariant does not allow"
                                inv_id
                          in
                          let error =
                            (Error.Verification Error.Invariant_arguments, loc, msg)
                          in
                          [ Stmt.mk_const_spec_error error ]
                        in
                        let assert_stmt =
                          Stmt.mk_assert_expr ~loc ~spec_error
                            (Expr.mk_eq ~loc inv.inv_snapshot
                               (Expr.mk_tuple ~loc full_args))
                        in
                        let stmt =
                          {
                            stmt with
                            stmt_desc = Basic (Use { use_desc with use_args = full_args });
                          }
                        in
                        Rewriter.return (Stmt.mk_block_stmt ~loc [ assert_stmt; stmt ])))
            | _ -> Error.internal_error stmt.stmt_loc "expected a predicate or invariant")
        | _ -> Error.internal_error stmt.stmt_loc "expected a call_def")
    | Basic (AUAction auaction_desc) -> (
        match auaction_desc.auaction_kind with
        | BindAU qual_iden ->
            let* () =
              Rewriter.set_user_state (drop_stale ~qis:[ qual_iden ] atomicity_state)
            in
            let loc = Stmt.to_loc stmt in
            let* au_token_var_decl =
              let name =
                QualIdent.from_ident
                  (ProgUtils.callable_au_token_ident ~loc
                     (QualIdent.unqualify curr_callable_name))
              in
              let* symbol = Rewriter.find name in
              match Rewriter.Symbol.orig_symbol symbol with
              | VarDef _ -> Rewriter.Symbol.reify_var_decl symbol
              | _ -> Error.internal_error stmt.stmt_loc "expected a var_def"
            in

            let assign_stmt =
              Stmt.mk_assign ~loc [ qual_iden ] (Expr.from_var_decl au_token_var_decl)
            in
            Rewriter.return assign_stmt
        | OpenAU open_au_desc ->
            let atomicity_state =
              drop_stale
                ~qis:(List.map open_au_desc.lhs ~f:Expr.to_qual_ident)
                atomicity_state
            in
            let* callable, concrete_args, implicit_args =
              callable_info open_au_desc.proc_qi
            in
            let* () =
              check_au_region_authority ~loc ~proc:open_au_desc.proc_qi
                ~formals:(concrete_args @ implicit_args)
                atomicity_state
                (open_au_desc.proc_args @ open_au_desc.lhs)
            in
            let* input_snapshot, input_init =
              freeze_au_values ~loc ~name:"$au_inputs"
                (open_au_desc.token :: open_au_desc.proc_args)
            in
            let token = Expr.mk_tuple_lookup ~loc input_snapshot 0 in
            let proc_args =
              List.mapi open_au_desc.proc_args ~f:(fun i _ ->
                  Expr.mk_tuple_lookup ~loc input_snapshot (i + 1))
            in
            let exhale_stmt =
              let error =
                ( Error.Verification Error.Atomic_token,
                  loc,
                  "Atomic token resource may not be available" )
              in
              Stmt.mk_exhale_expr
                ~cmnt:("OpenAU: " ^ Stmt.to_string stmt)
                ~spec_error:[ Stmt.mk_const_spec_error error ]
                ~loc
                (Expr.mk_app ~loc ~typ:Type.perm (AUPred open_au_desc.proc_qi)
                   [ token; Expr.mk_tuple proc_args ])
            in

            let* () =
              Rewriter.Logs.debug (fun printers m ->
                  m
                    "Elaboration.rewrite_au_cmnds: OpenAU: call_ident = %a; proc_args = \
                     %a; implicit_args = %a"
                    QualIdent.pr open_au_desc.proc_qi printers.pr_expr_list
                    open_au_desc.proc_args printers.pr_expr_list open_au_desc.lhs)
            in

            (* if *)
            let alpha_renaming_map =
              List.fold2_exn
                (concrete_args @ implicit_args)
                (proc_args @ open_au_desc.lhs)
                ~init:(Map.empty (module QualIdent))
                ~f:(fun acc_map implicit_arg bound_var ->
                  Map.add_exn acc_map
                    ~key:(QualIdent.from_ident implicit_arg.var_name)
                    ~data:bound_var)
            in

            let witness_havocs =
              List.map open_au_desc.lhs ~f:(fun value ->
                  Stmt.mk_havoc ~loc (Expr.to_qual_ident value))
            in
            let inhale_stmts =
              List.filter_map callable.call_decl_precond ~f:(fun spec ->
                  if not spec.spec_atomic then None
                  else
                    Some
                      (Stmt.mk_inhale_expr
                         ~cmnt:("OpenAU: " ^ Stmt.to_string stmt)
                         ~loc
                         (Expr.alpha_renaming spec.spec_form alpha_renaming_map)))
            in

            let* flag, flag_init = fresh_updated_flag ~loc "$au_updated" in
            let* atomicity_state, marker_stmts =
              open_outermost ~loc
                ~written:
                  (List.concat_map open_au_desc.lhs ~f:(fun expr ->
                       Set.to_list (Expr.local_vars expr)))
                atomicity_state
            in
            let* implicit_snapshot, implicit_init =
              freeze_au_values ~loc ~name:"$au_implicit" open_au_desc.lhs
            in
            let atomicity_state =
              open_au
                {
                  token;
                  source_token = open_au_desc.token;
                  au_input_snapshot = input_snapshot;
                  au_implicit_snapshot = implicit_snapshot;
                  au_origins = Expr.local_vars input_snapshot;
                  callable = open_au_desc.proc_qi;
                  callable_args = proc_args;
                  implicit_bound_vars =
                    (match open_au_desc.lhs with
                    | [ _ ] -> [ implicit_snapshot ]
                    | values ->
                        List.mapi values ~f:(fun i _ ->
                            Expr.mk_tuple_lookup ~loc implicit_snapshot i));
                  au_loc = loc;
                  au_updated = false;
                  au_updated_flag = flag;
                }
                atomicity_state
            in
            let* _ = Rewriter.set_user_state atomicity_state in

            let new_stmt =
              Stmt.mk_block_stmt ~loc
                (marker_stmts @ input_init @ [ exhale_stmt ] @ witness_havocs
               @ inhale_stmts @ implicit_init @ [ flag_init ])
            in

            Rewriter.return new_stmt
        | AbortAU _ | CommitAU _ ->
            let token, proc_args =
              match auaction_desc.auaction_kind with
              | AbortAU au_desc -> (au_desc.token, au_desc.proc_args)
              | CommitAU au_desc -> (au_desc.token, au_desc.proc_args)
              | _ -> assert false
            in
            let* callable =
              match Expr.to_type token with
              | Type.App (AtomicToken callable, [], _) -> Rewriter.resolve callable
              | _ -> Error.internal_error loc "expected an atomic token"
            in
            let opened_au_token =
              match atomicity_state.au_opened with
              | [ opened ] when QualIdent.equal opened.callable callable -> opened
              | _ ->
                  Error.verification_error ~code:Error.Atomic_update stmt.stmt_loc
                    (Printf.sprintf
                       !"Cannot %{String}: atomic token %{String} is not open"
                       (auaction_kind_to_string auaction_desc.auaction_kind)
                       (Expr.to_source_string token))
            in
            let identity_check =
              let operation = auaction_kind_to_string auaction_desc.auaction_kind in
              let spec_error =
                [
                  Stmt.mk_const_spec_error
                    ( Error.Verification Error.Atomic_update,
                      loc,
                      "The token or arguments of " ^ operation
                      ^ " may differ from the open atomic update" );
                  Stmt.mk_const_spec_error
                    ( Error.RelatedLoc,
                      opened_au_token.au_loc,
                      "This atomic update was opened here" );
                ]
              in
              Stmt.mk_assert_expr ~loc ~spec_error
                (Expr.mk_eq ~loc
                   (Expr.mk_tuple ~loc (token :: proc_args))
                   opened_au_token.au_input_snapshot)
            in

            let* callable_decl =
              let* symbol = Rewriter.find opened_au_token.callable in
              match Rewriter.Symbol.orig_symbol symbol with
              | CallDef _ -> Rewriter.Symbol.reify_callable_decl symbol
              | _ -> Error.internal_error stmt.stmt_loc "expected a call_def"
            in

            let* () =
              Rewriter.Logs.debug (fun printers m ->
                  m
                    "Elaboration.rewrite_au_cmnds: Abort/Commit AU: call_ident = %a; \
                     callable_args = %a"
                    QualIdent.pr opened_au_token.callable printers.pr_expr_list
                    (opened_au_token.callable_args @ opened_au_token.implicit_bound_vars))
            in

            let alpha_renaming_map = au_renaming callable_decl opened_au_token in

            (* A commit holds the results it was given, also once the variables they were
               read from are assigned again: a return takes its private results from it. *)
            let* committed_results, results_init =
              match auaction_desc.auaction_kind with
              | CommitAU { proc_rets = [ result ]; _ } ->
                  let+ snapshot, init =
                    freeze_au_values ~loc ~name:"$au_results" [ result ]
                  in
                  ([ snapshot ], init)
              | CommitAU { proc_rets; _ } ->
                  let+ snapshot, init =
                    freeze_au_values ~loc ~name:"$au_results" proc_rets
                  in
                  ( List.mapi proc_rets ~f:(fun i _ ->
                        Expr.mk_tuple_lookup ~loc snapshot i),
                    init )
              | _ -> Rewriter.return ([], [])
            in

            let exhale_stmts, inhale_stmt, atomicity_state =
              match auaction_desc.auaction_kind with
              | AbortAU abort_au_desc ->
                  let loc = Stmt.to_loc stmt in

                  let exhale_stmts =
                    List.filter_map callable_decl.call_decl_precond ~f:(fun spec ->
                        if not spec.spec_atomic then None
                        else
                          let error =
                            ( Error.Verification Error.Abort,
                              loc,
                              "An atomic precondition may no longer hold when aborting \
                               the atomic update." )
                          in
                          Some
                            (Stmt.mk_exhale_expr
                               ~cmnt:("AbortAU: " ^ Stmt.to_string stmt)
                               ~loc
                               ~spec_error:
                                 (Stmt.mk_const_spec_error error :: spec.spec_error)
                               (Expr.alpha_renaming spec.spec_form alpha_renaming_map)))
                  in

                  let inhale_stmt =
                    Stmt.mk_inhale_expr
                      ~cmnt:("AbortAU: " ^ Stmt.to_string stmt)
                      ~loc
                      (Expr.mk_app ~loc ~typ:Type.perm (AUPred opened_au_token.callable)
                         [
                           opened_au_token.token;
                           Expr.mk_tuple opened_au_token.callable_args;
                         ])
                  in

                  let atomicity_state = close_au atomicity_state in

                  (exhale_stmts, inhale_stmt, atomicity_state)
              | CommitAU commit_au_desc ->
                  let loc = Stmt.to_loc stmt in

                  let alpha_renaming_map =
                    List.fold2_exn callable_decl.call_decl_returns
                      commit_au_desc.proc_rets ~init:alpha_renaming_map
                      ~f:(fun acc_map formal_arg actual_arg ->
                        Map.add_exn acc_map
                          ~key:(QualIdent.from_ident formal_arg.var_name)
                          ~data:actual_arg)
                  in

                  let exhale_stmts =
                    List.filter_map callable_decl.call_decl_postcond ~f:(fun spec ->
                        if not spec.spec_atomic then None
                        else
                          let error =
                            ( Error.Verification Error.Commit,
                              loc,
                              "An atomic postcondition may not hold at this commit point"
                            )
                          in
                          Some
                            (Stmt.mk_exhale_expr
                               ~cmnt:("CommitAU: " ^ Stmt.to_string stmt)
                               ~loc
                               ~spec_error:
                                 (Stmt.mk_const_spec_error error :: spec.spec_error)
                               (Expr.alpha_renaming spec.spec_form alpha_renaming_map)))
                  in

                  let inhale_stmt =
                    Stmt.mk_inhale_expr
                      ~cmnt:("CommitAU: " ^ Stmt.to_string stmt)
                      ~loc
                      (Expr.mk_app ~loc ~typ:Type.perm
                         (AUPredCommit opened_au_token.callable)
                         [
                           opened_au_token.token;
                           Expr.mk_tuple opened_au_token.callable_args;
                           Expr.mk_tuple committed_results;
                         ])
                  in

                  let atomicity_state = close_au atomicity_state in

                  (exhale_stmts, inhale_stmt, atomicity_state)
              | _ -> assert false
            in

            (* Committing its own update fixes the binders its private postconditions see. *)
            let* current = Rewriter.current_scope_id in
            let committed_stmts =
              match auaction_desc.auaction_kind with
              | CommitAU _ when QualIdent.equal current opened_au_token.callable ->
                  List.map (ProgUtils.committed_implicits callable_decl) ~f:(fun formal ->
                      Stmt.mk_assign ~loc
                        [
                          QualIdent.from_ident
                            (ProgUtils.au_committed_ident ~loc formal.var_name);
                        ]
                        (Map.find_exn alpha_renaming_map
                           (QualIdent.from_ident formal.var_name)))
              | _ -> []
            in
            let new_stmt =
              Stmt.mk_block_stmt ~loc
                ((identity_check :: exhale_stmts)
                @ results_init
                @ (inhale_stmt :: committed_stmts))
            in

            let* _ = Rewriter.set_user_state atomicity_state in

            Rewriter.return new_stmt)
    | StmtExt stmt_ext ->
        (* [Rewriter.Stmt.descend] deliberately doesn't enter a [StmtExt]'s
           nested statements (its hook is pinned to the unit user state), so
           whatever they are is folded into the extension's own answer here. *)
        let* ext_hooks = Rewriter.current_ext_hooks in
        let atomicity_state =
          drop_stale_idents
            ~idents:(ext_hooks.stmt_ext_local_vars_modified stmt_ext)
            atomicity_state
        in
        let atomicity_state =
          take_ext_step ~loc (ext_hooks.stmt_ext_atomicity stmt_ext) atomicity_state
        in
        let* _ = Rewriter.set_user_state atomicity_state in
        Rewriter.return stmt
    | Block { block_kind = Atomic; _ } ->
        (* `--strict`: the block is the one construct whose claim the verifier takes on
           trust rather than checking -- there is no model of the target machine, and no
           scheduler, to check it against. That puts it in the same class as an explicit
           `free`, which `--strict` already flags, so flag it here too.

           No library-source exclusion needed here, unlike the `free`/`decreases`
           warnings: the standard library is loaded with [Ast.Module.set_unit_free],
           which strips a concrete proc's body before type-checking even begins, so an
           embedded primitive's `atomic` block never reaches this rewrite pass at all --
           there is nothing here to warn about. (A file checked directly as an ordinary
           program, library source or not, is never force-freed and is genuinely
           reverified, so it warns like any other input -- as it should.) *)
        let* () =
          let* cli_config = Rewriter.current_cli_config in
          if not cli_config.cli_strict then Rewriter.return ()
          else
            Rewriter.warning loc
              "this `atomic` block's body is assumed to be a single machine step, not \
               checked; Raven has no model of the target machine to verify that against"
        in
        (* One step to the enclosing context, however many statements inside. *)
        let outer = take_atomic_step ~loc atomicity_state in
        let* _ = Rewriter.set_user_state { outer with in_atomic_block = true } in
        let* stmt = Rewriter.Stmt.descend stmt ~f:rewrite_au_cmnds in
        let* inner = Rewriter.current_user_state in
        (* Anything opened inside must be closed inside: an invariant held across
           the block's boundary is held across a step boundary, which is what the
           one-step rule exists to police. The same instances must be open on
           both sides, not merely as many. *)
        let* () =
          (* At most one AU is open at a time (see [open_au]), so plain list
             equality is order-insensitive there. *)
          if
            same_open_invs inner.invs_opened outer.invs_opened
            && List.equal same_open_au inner.au_opened outer.au_opened
          then Rewriter.return ()
          else
            Error.verification_error ~code:Error.Atomicity loc
              "An invariant or atomic update opened inside an atomic block must also be \
               closed inside it"
        in
        (* A close inside the body clears the step flag, but the block's step
           still counts against whatever is open after it. *)
        let* _ =
          Rewriter.set_user_state
            {
              inner with
              in_atomic_block = outer.in_atomic_block;
              atomic_step_taken = outer.atomic_step_taken;
            }
        in
        Rewriter.return stmt
    | Cond cond_desc ->
        let* then_stmt = rewrite_au_cmnds cond_desc.cond_then in
        let* then_atomicity_state = Rewriter.current_user_state in

        let* _ = Rewriter.set_user_state atomicity_state in
        let* else_stmt = rewrite_au_cmnds cond_desc.cond_else in
        let* else_atomicity_state = Rewriter.current_user_state in

        (* What an arm that returns leaves open does not reach the join. *)
        let skip_opened ~returning ~other =
          { returning with invs_opened = other.invs_opened; au_opened = other.au_opened }
        in
        (* Nor does what an arm that ends in [assume false] leaves of the mask. *)
        let skip_dead ~dead ~other =
          {
            (skip_opened ~returning:dead ~other) with
            mask = other.mask;
            exact_mask = other.exact_mask;
            exact_candidates = other.exact_candidates;
            region_candidates = other.region_candidates;
            conditional_candidates = other.conditional_candidates;
          }
        in
        let then_atomicity_state, else_atomicity_state =
          match
            (ends_in_false cond_desc.cond_then, ends_in_false cond_desc.cond_else)
          with
          | true, false ->
              ( skip_dead ~dead:then_atomicity_state ~other:else_atomicity_state,
                else_atomicity_state )
          | false, true ->
              ( then_atomicity_state,
                skip_dead ~dead:else_atomicity_state ~other:then_atomicity_state )
          | _ -> (then_atomicity_state, else_atomicity_state)
        in
        let then_atomicity_state, else_atomicity_state =
          match
            (always_returns cond_desc.cond_then, always_returns cond_desc.cond_else)
          with
          | true, false ->
              ( skip_opened ~returning:then_atomicity_state ~other:else_atomicity_state,
                else_atomicity_state )
          | false, true ->
              ( then_atomicity_state,
                skip_opened ~returning:else_atomicity_state ~other:then_atomicity_state )
          | _ -> (then_atomicity_state, else_atomicity_state)
        in
        let if_else_atomicity_states_equal =
          same_open_invs then_atomicity_state.invs_opened else_atomicity_state.invs_opened
          && List.equal same_au_contract then_atomicity_state.au_opened
               else_atomicity_state.au_opened
        in

        if if_else_atomicity_states_equal then
          (* Obligations from either arm survive; credit must hold on both arms. *)
          let else_atomicity_state =
            {
              else_atomicity_state with
              mask =
                Callable.mask_inter then_atomicity_state.mask else_atomicity_state.mask;
              exact_mask =
                Callable.mask_inter then_atomicity_state.exact_mask
                  else_atomicity_state.exact_mask;
              conditional_candidates =
                List.filter then_atomicity_state.conditional_candidates ~f:(fun grant ->
                    List.exists else_atomicity_state.conditional_candidates
                      ~f:(fun other ->
                        NamespaceContract.compare_guarded_grant grant other = 0));
              exact_candidates =
                Callable.mask_inter then_atomicity_state.exact_candidates
                  else_atomicity_state.exact_candidates;
              region_candidates =
                Callable.mask_inter then_atomicity_state.region_candidates
                  else_atomicity_state.region_candidates;
              separation =
                union_separation then_atomicity_state.separation
                  else_atomicity_state.separation;
              callees =
                Set.union then_atomicity_state.callees else_atomicity_state.callees;
              loop_masks =
                then_atomicity_state.loop_masks @ else_atomicity_state.loop_masks;
              invs_opened =
                join_ghost_updates ~from:then_atomicity_state.invs_opened
                  else_atomicity_state.invs_opened;
              au_opened =
                join_au_updates ~from:then_atomicity_state.au_opened
                  else_atomicity_state.au_opened;
              pred_steps =
                common_pred_steps then_atomicity_state.pred_steps
                  else_atomicity_state.pred_steps;
              openings =
                join_openings then_atomicity_state.openings else_atomicity_state.openings;
              claims =
                join_claims ~before:atomicity_state then_atomicity_state.claims
                  else_atomicity_state.claims;
              markers =
                List.dedup_and_sort ~compare:Ident.compare
                  (then_atomicity_state.markers @ else_atomicity_state.markers);
              pending_ordinary_posts =
                List.dedup_and_sort
                  ~compare:(fun (left, _) (right, _) -> Ident.compare left right)
                  (then_atomicity_state.pending_ordinary_posts
                 @ else_atomicity_state.pending_ordinary_posts);
              ordinary_post_flags =
                List.dedup_and_sort ~compare:Ident.compare
                  (then_atomicity_state.ordinary_post_flags
                 @ else_atomicity_state.ordinary_post_flags);
            }
          in
          let* _ = Rewriter.set_user_state else_atomicity_state in
          let then_stmt =
            match
              snapshot_sync_stmts ~loc ~from:then_atomicity_state.invs_opened
                ~into:else_atomicity_state.invs_opened
              @ au_snapshot_sync_stmts ~loc ~from:then_atomicity_state.au_opened
                  ~into:else_atomicity_state.au_opened
            with
            | [] -> then_stmt
            | sync -> Stmt.mk_block_stmt ~loc (then_stmt :: sync)
          in
          let new_stmt =
            {
              stmt with
              stmt_desc =
                Cond { cond_desc with cond_then = then_stmt; cond_else = else_stmt };
            }
          in

          if is_ghost_scope then Rewriter.return new_stmt
          else
            (* The conditional itself is not a step: evaluating the test is
               thread-local (heap reads aren't permitted in a condition, so
               it only inspects locals) and hence unobservable by interfering
               threads. Only one arm runs, so the pair costs whatever the
               more expensive arm costs -- taking the disjunction here lets a
               conditional whose arms each take a single atomic step sit
               inside an open invariant or atomic update, while still
               rejecting a further step after the join. *)
            let atomicity_state =
              {
                else_atomicity_state with
                atomic_step_taken =
                  then_atomicity_state.atomic_step_taken
                  || else_atomicity_state.atomic_step_taken;
              }
            in
            let* _ = Rewriter.set_user_state atomicity_state in
            Rewriter.return new_stmt
        else
          Error.verification_error ~code:Error.Atomicity stmt.stmt_loc
            "Inconsistent atomicity states in then and else branches"
    | Loop _ ->
        Error.internal_error loc
          "Namespace atomicity analysis requires loops to be desugared first"
    | _ -> Rewriter.Stmt.descend stmt ~f:rewrite_au_cmnds
  in

  let* stmt = rewrite_au_cmnds stmt in
  let* atomicity_state = Rewriter.current_user_state in

  if List.is_empty atomicity_state.au_opened && List.is_empty atomicity_state.invs_opened
  then Rewriter.return stmt
  else unclosed_error ~body_loc:stmt.stmt_loc atomicity_state

(* Replaces the marker of each opening by the setup of its claim, if any. *)
let place_claims (state : atomicity_check) (stmt : Stmt.t) :
    (Stmt.t, atomicity_check) Rewriter.t_ext =
  let rec place (stmt : Stmt.t) =
    match stmt.stmt_desc with
    | Basic (Assign { assign_lhs = [ marker ]; _ })
      when QualIdent.is_local marker
           && List.mem state.markers (QualIdent.unqualify marker) ~equal:Ident.equal ->
        let setup =
          List.find state.claims ~f:(fun claim ->
              Ident.equal claim.claimed (QualIdent.unqualify marker))
          |> Option.value_map ~default:[] ~f:(fun claim -> claim.setup)
        in
        Rewriter.return (Stmt.mk_block_stmt ~loc:stmt.stmt_loc setup)
    | _ -> Rewriter.Stmt.descend stmt ~f:place
  in
  place stmt

let analyze ~namespace_draft (c : Callable.t) : (namespace_analysis, 'a) Rewriter.t_ext =
  let open Rewriter.Syntax in
  let* scope_id = Rewriter.current_scope_id in
  let* mask, separation =
    let+ summary = NamespaceInference.find_callable namespace_draft scope_id in
    let summary = Option.value_exn summary in
    (summary.requires, summary.separation)
  in
  let* exposure =
    let* inferred = NamespaceInference.exposed_specs c.call_decl in
    let+ exposure =
      NamespaceEntailment.exposure namespace_draft.entailment ~supplied:mask inferred
    in
    List.map exposure ~f:(fun (head, _) -> (head, [])) |> Callable.mask_canon
  in
  let* ext_hooks = Rewriter.current_ext_hooks in
  let written =
    match c.call_def with
    | ProcDef { proc_body = Some body } -> vars_written_within ~ext_hooks body
    | ProcDef { proc_body = None } | FuncDef _ -> []
  in
  let stable_formals =
    List.filter_map c.call_decl.call_decl_formals ~f:(fun formal ->
        Option.some_if
          (not (List.mem written formal.var_name ~equal:Ident.equal))
          formal.var_name)
    |> Set.of_list (module Ident)
  in
  Logs.debug (fun m ->
      m
        "Elaboration.rewrite_atomicity_analysis: Rewriting atomicity analysis for \
         callable: %a"
        QualIdent.pr scope_id);
  Rewriter.eval_with_user_state
    ~init:
      {
        au_opened = [];
        invs_opened = [];
        pred_steps = [];
        atomic_step_taken = false;
        openings = [];
        claims = [];
        pending_ordinary_posts = [];
        ordinary_post_flags = [];
        markers = [];
        in_atomic_block = false;
        mask;
        exact_mask = [];
        exposure;
        exact_candidates = [];
        region_candidates = [];
        conditional_candidates = [];
        case_obligations = [];
        namespace_draft;
        separation;
        callees = Set.empty (module QualIdent);
        loop_masks = [];
        scope = scope_id;
        stable_formals;
      }
    (let* callable = Rewriter.Callable.rewrite_stmts ~f:rewrite_au_cmnds c in
     let* (state : atomicity_check) = Rewriter.current_user_state in
     let+ callable = Rewriter.Callable.rewrite_stmts ~f:(place_claims state) callable in
     let callable =
       match callable.call_def with
       | ProcDef { proc_body = Some body }
         when not (List.is_empty state.ordinary_post_flags) ->
           let init =
             List.map state.ordinary_post_flags ~f:(fun flag ->
                 Stmt.mk_assign ~loc:body.stmt_loc ~is_init:true
                   [ QualIdent.from_ident flag ]
                   (Expr.mk_bool ~loc:body.stmt_loc false))
           in
           {
             callable with
             call_def =
               ProcDef
                 {
                   proc_body =
                     Some (Stmt.mk_block_stmt ~loc:body.stmt_loc (init @ [ body ]));
                 };
           }
       | _ -> callable
     in
     {
       callable;
       separation = state.separation;
       callees = state.callees;
       loop_masks = state.loop_masks;
     })

(** Collect draft assumptions after elaboration preparation (including loop desugaring),
    without installing a frozen contract. *)
let collect_namespace_requirements draft c = analyze ~namespace_draft:draft c
