(** Crash points: the checks that a procedure's crash condition holds wherever a crash can
    be observed. A crash happens between physical steps; ghost code is a sequence of
    updates, so it suffices to check the condition at the end of each ghost segment,
    before the next physical step that may change resources, and at exit. A check is
    skipped while nothing the condition names has changed since the last one. *)

open Base
open Ast
open Util

type Stmt.contract_ext += Crashes of Stmt.spec

(** A procedure that runs after a crash. *)
type Callable.call_modifier += Recovery

(** [durable pred]: a predicate whose body names only durable state, or, without a body,
    is assumed to. *)
type Callable.call_modifier += DurablePred

let is_durable_pred (decl : Callable.call_decl) =
  List.exists decl.call_decl_modifiers ~f:(function DurablePred -> true | _ -> false)

(** [crash with { proof }]: ghost code that runs at the next crash point, before its
    check. *)
type Stmt.stmt_ext += CrashWith of Stmt.t

(** [crashes with { proof }] on a procedure: the proof of each crash point that has none
    of its own. *)
type Stmt.contract_ext += CrashProof of Stmt.t

(** An invariant's crash part, [crashes part with token]: the durable part of its body,
    which the holder of the exclusive [token], a ghost field location, has at a crash. A
    token of type [Library.DisjSet[K]] is keyed: the part is then [forall k :: D(k)], and
    the holder of the fragment [set({k})] has [D(k)]; the body need not entail [D(k)] at
    the keys whose fragments it holds. With [lent flag], a ghost [Bool] field location,
    the part may be lent: the body entails it only while [flag] is [false], and a loan's
    holder covers it otherwise. A flag of type [Map[K, Bool]] lends the part key by key:
    the part is then [forall k :: D(k)], and the body entails [D(k)] while [flag[k]] is
    [false]. A [proof] is ghost code that shows the body entails the part. *)
type Stmt.contract_ext +=
  | CrashPart of {
      part : Stmt.spec;
      token : expr;
      lent : expr option;
      proof : Stmt.t option;
    }

type loan_ref = {
  instance : expr;
  key : expr option;
  over : (Type.var_decl * expr) option;
}
(** The crash part of [instance], an invariant's application, or with a [key] its part at
    [key]. With [over], [(k, c)], the parts at each key [k] with [c], the key being [k]:
    [forall k :: c ==> I(args)[k]], whose [args] may mention [k]. *)

(** [lends I(args)] and [repays I(args)], or [I(args)[k]], or
    [forall k :: c ==> I(args)[k]]: a procedure returns holding loans of crash parts, or
    takes them; on a loop, the loans its iterations hold. *)
type Stmt.contract_ext += Lends of loan_ref | Repays of loan_ref

(** [lend I(args);] and [repay I(args);], or [I(args)[k]]: lend a crash part of an
    invariant whose body is open, or take a loan back. *)
type Stmt.stmt_ext += Lend of loan_ref | Repay of loan_ref

let map_loan_ref ~f { instance; key; over } =
  {
    instance = f instance;
    key = Option.map key ~f;
    over = Option.map over ~f:(fun (k, cond) -> (k, f cond));
  }

let is_mixfix_lookup qi =
  QualIdent.is_local qi && String.equal (Ident.name (QualIdent.unqualify qi)) "_[_]"

(** [e] split into a loan reference: [I(args)[k]] parses as the mixfix [_[_]]. *)
let loan_ref_of_expr (e : expr) : loan_ref =
  match e with
  | App (Var qi, [ instance; key ], _) when is_mixfix_lookup qi ->
      { instance; key = Some key; over = None }
  | Binder
      (Forall, [ k ], [], App (Impl, [ cond; App (Var qi, [ instance; key ], _) ], _), _)
    when is_mixfix_lookup qi ->
      { instance; key = Some key; over = Some (k, cond) }
  | _ -> { instance = e; key = None; over = None }

(** [crash from A]: in a crash proof, trades the tokens of the crash parts of the
    invariants in the assertion [A] for the parts. *)
type Stmt.stmt_ext += CrashFrom of expr

(** [I(args)[k]] in a [crash from], operands [I(args)] and [k]: the invariant's keyed
    crash part at [k]. *)
type Expr.expr_ext += CrashKey

let crash_part (decl : Callable.call_decl) : (Stmt.spec * expr) option =
  List.find_map decl.call_decl_contract_ext ~f:(function
    | CrashPart { part; token; _ } -> Some (part, token)
    | _ -> None)

(** The lent flag of an invariant's crash part, if it may be lent. *)
let lent_flag (decl : Callable.call_decl) : expr option =
  List.find_map decl.call_decl_contract_ext ~f:(function
    | CrashPart { lent; _ } -> lent
    | _ -> None)

(** The loans a procedure returns holding and those it takes. *)
let default_proof (decl : Callable.call_decl) : Stmt.t option =
  List.find_map decl.call_decl_contract_ext ~f:(function
    | CrashProof proof -> Some proof
    | _ -> None)

let lends (decl : Callable.call_decl) =
  List.filter_map decl.call_decl_contract_ext ~f:(function
    | Lends e -> Some e
    | _ -> None)

let repays (decl : Callable.call_decl) =
  List.filter_map decl.call_decl_contract_ext ~f:(function
    | Repays e -> Some e
    | _ -> None)

let crash_from_msg = "crash from is allowed only in a crash proof"
let crash_key_msg = "A crash part at a key, I(args)[k], is allowed only in crash from"

(** A field whose state survives a crash. *)
type Module.field_ext += Durable

let is_durable (field : Module.field_def) =
  List.exists field.field_ext ~f:(function Durable -> true | _ -> false)

let crash_specs (decl : Callable.call_decl) : Stmt.spec list =
  List.filter_map decl.call_decl_contract_ext ~f:(function
    | Crashes spec -> Some spec
    | _ -> None)

(** A callable's crash condition, with inline predicates expanded, if it has one. *)
let condition (decl : Callable.call_decl) : expr option Rewriter.t =
  let open Rewriter.Syntax in
  match crash_specs decl with
  | [] -> Rewriter.return None
  | spec :: _ as specs ->
      let+ e =
        Elaboration.rewrite_inline_preds_expr
          (Set.empty (module QualIdent))
          (Expr.mk_and ~loc:(Expr.to_loc spec.spec_form)
             (List.map specs ~f:(fun spec -> spec.Stmt.spec_form)))
      in
      Some e

let error_kind =
  Error.Verification (Error.Extension { extension = "crash"; name = "crash-condition" })

(** The callable a call or a predicate use names, if it is one. *)
let find_callable (qi : qual_ident) : Callable.t option Rewriter.t =
  let open Rewriter.Syntax in
  let* resolved = Rewriter.resolve_and_find_opt ~read_only:true qi in
  match resolved with
  | None -> Rewriter.return None
  | Some (_, symbol) -> (
      let+ symbol = Rewriter.Symbol.reify symbol in
      match symbol with Module.CallDef callable -> Some callable | _ -> None)

(** The family of the abstract predicates: a lemma may turn one into any resources. *)
let abstract_family = QualIdent.from_ident (Ident.make Loc.dummy "$abstract" 0)

(** The resource families an assertion depends on: its fields, predicates and invariants,
    and those of the bodies of its predicates, which a proof may fold or unfold; with
    [abstract_family] for a predicate without a body. *)
let families (e : expr) : QualIdentSet.t Rewriter.t =
  let open Rewriter.Syntax in
  let rec names acc (e : expr) =
    match e with
    | App (Var qi, args, _) -> List.fold args ~init:(Set.add acc qi) ~f:names
    | App (_, args, _) -> List.fold args ~init:acc ~f:names
    | Binder (_, _, _, body, _) -> names acc body
  in
  let rec collect fams e =
    let candidates = Set.to_list (names (Set.empty (module QualIdent)) e) in
    Rewriter.List.fold_left candidates ~init:fams ~f:(fun fams qi ->
        let* resolved = Rewriter.resolve_and_find_opt ~read_only:true qi in
        match resolved with
        | Some (name, _) when Set.mem fams name -> Rewriter.return fams
        | None -> Rewriter.return fams
        | Some (name, symbol) -> (
            let* symbol = Rewriter.Symbol.reify symbol in
            match symbol with
            | Module.FieldDef _ -> Rewriter.return (Set.add fams name)
            | Module.CallDef
                {
                  call_decl = { call_decl_kind = Pred; _ };
                  call_def = FuncDef { func_body = Some body };
                } ->
                collect (Set.add fams name) body
            | Module.CallDef
                { call_decl = { call_decl_kind = Pred | Invariant; _ }; call_def } ->
                let fams = Set.add fams name in
                begin match call_def with
                | FuncDef { func_body = None } ->
                    Rewriter.return (Set.add fams abstract_family)
                | _ -> Rewriter.return fams
                end
            | _ -> Rewriter.return fams))
  in
  collect (Set.empty (module QualIdent)) e

let specs_families (specs : Stmt.spec list) : QualIdentSet.t Rewriter.t =
  let open Rewriter.Syntax in
  let+ sets = Rewriter.List.map specs ~f:(fun spec -> families spec.Stmt.spec_form) in
  Set.union_list (module QualIdent) sets

let is_atomic_spec (decl : Callable.call_decl) =
  List.exists (decl.call_decl_precond @ decl.call_decl_postcond) ~f:(fun spec ->
      spec.Stmt.spec_atomic)

let non_atomic specs = List.filter specs ~f:(fun spec -> not spec.Stmt.spec_atomic)

type context = {
  condition : expr;
  source_condition : expr;  (** As written, for comparisons with callees'. *)
  condition_loc : location;
  condition_families : QualIdentSet.t;
  decl : Callable.call_decl;  (** The procedure's declaration. *)
  default_proof : Stmt.t option;  (** The proof of points without one of their own. *)
  assigned : IdentSet.t;  (** The variables the procedure assigns. *)
}
(** The procedure being checked: its crash condition and the families it names. *)

(** The default proof at the crash point at [loc]: its statements there, and its
    assertions related to it. *)
let default_point loc =
  Stmt.mk_const_spec_error
    (Error.RelatedLoc, loc, "The default crash proof runs at this crash point")

let rec default_at ~loc (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let stmt = { stmt with stmt_loc = loc } in
  match stmt.stmt_desc with
  | Basic (Spec (kind, spec)) ->
      let spec = { spec with spec_error = spec.spec_error @ [ default_point loc ] } in
      Rewriter.return { stmt with stmt_desc = Basic (Spec (kind, spec)) }
  | _ -> Rewriter.Stmt.descend ~f:(default_at ~loc) stmt

type proof = { proof_stmt : Stmt.t; default_at : location option }
(** The proof of a crash point, and for the default the point. *)

(** The proof of the crash point at [loc]: its own, or the default. *)
let proof_at ctx ~loc (proof : Stmt.t option) : proof option =
  match (proof, ctx.default_proof) with
  | Some proof_stmt, _ -> Some { proof_stmt; default_at = None }
  | None, Some proof_stmt -> Some { proof_stmt; default_at = Some loc }
  | None, None -> None

(** Whether [proof] is the default proof. *)
let is_default (proof : proof option) =
  match proof with Some { default_at = Some _; _ } -> true | _ -> false

type state = {
  dirty : bool;
      (** Whether a family of the condition may have changed since the check. *)
  region : int;  (** Open invariants and atomic updates: no crash is observed inside. *)
  proof : Stmt.t option;  (** The proof of [crash with] for the next crash point. *)
  committed_proof : Stmt.t option;
      (** The proof of a [crash with] right after a call, for the check after a logically
          atomic callee commits. *)
  families : family list;  (** The families of the loans so far. *)
  bounds : expr list option Map.M(Ident).t;
      (** By a family's variable, the keys it may hold, as written, if known: a bound that
          decides which checks need its loans. A whole loan's key is [true]. *)
  loop_invs : QualIdentSet.t;
      (** In a loop, the invariants whose loans it changes: their bounds are unknown. *)
  live : bool;  (** Whether a return is still ahead. *)
  changed : IdentSet.t;  (** The families whose loans changed, by their variables. *)
  guard_vars : Type.var_decl list;  (** The variables the lowering of loans needs. *)
  default_used : bool;  (** Whether a crash point has used the default proof. *)
}

and family = {
  inv : qual_ident;
  key : Type.var_decl option;
  args : expr list;
  part : expr;
  trigs : expr list list;
  lent : Type.var_decl;
  loan_loc : location;
  known : expr list option;
}
(** Loans of the crash parts of instances of [inv], which their holder covers at every
    crash. For a part lent by key, the loans of the parts [part] of [inv(args)] at each
    [key] in the set [lent], with [args] and [part], triggered by [trigs], over [key];
    otherwise the loan of the part [part] of [inv(args)] if the Boolean [lent] holds. A
    check needs the parts only at the keys [known], if known. *)

let initial =
  {
    dirty = true;
    region = 0;
    proof = None;
    committed_proof = None;
    families = [];
    bounds = Map.empty (module Ident);
    loop_invs = Set.empty (module QualIdent);
    live = true;
    changed = Set.empty (module Ident);
    guard_vars = [];
    default_used = false;
  }

(** Whether resources of the families [fams] may bear on the condition: a shared family,
    or an abstract predicate on either side. *)
let touches ctx fams =
  let abstract s = Set.mem s abstract_family in
  (not (Set.is_empty (Set.inter fams ctx.condition_families)))
  || (not (Set.is_empty fams))
     && (not (Set.is_empty ctx.condition_families))
     && (abstract fams || abstract ctx.condition_families)

let bound state (f : family) =
  Option.value (Map.find state.bounds f.lent.var_name) ~default:(Some [])

(** The families that may hold loans, each with the keys it may hold, if known. *)
let held state =
  List.filter_map state.families ~f:(fun f ->
      match bound state f with
      | Some [] -> None
      | known -> Some { f with known = Option.map known ~f:List.rev })

(** Whether a step may change what the checks need: with loans, any step. *)
let dirties state touched = touched || not (List.is_empty (held state))

let is_true (e : expr) = match e with App (Bool true, [], _) -> true | _ -> false

(** Whether a check is trivial: no condition and no loans. *)
let trivial ctx families = is_true ctx.condition && List.is_empty families

let var_expr (var : Type.var_decl) = Expr.from_var_decl var

let subst_var (var : Type.var_decl) (by : expr) (e : expr) =
  Expr.alpha_renaming e
    (Map.singleton (module QualIdent) (QualIdent.from_ident var.var_name) by)

let fresh_var ~loc name typ = Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc name) typ
let set_type ~loc key_type = Type.mk_set loc key_type |> Type.set_ghost true

(** The set [{ j :: body }], with [j] of type [key_type]. *)
let set_compr ~loc (j : Type.var_decl) body =
  Expr.mk_binder ~loc ~typ:(set_type ~loc j.var_type) Compr [ j ] body

let mem ~loc set (key : expr) = Expr.mk_maplookup ~loc set key

(** [unless cond part]: [part] if [cond] does not hold. *)
let unless ~loc cond part = Expr.mk_ite ~loc cond (Expr.mk_bool ~loc true) part

(** The part [p] of a family's crash part for its key under [cond]: the condition goes
    into the guard of [p], where a resource quantifier has it. *)
let guard_part ~loc cond (p : expr) =
  match p with
  | App (Impl, [ guard; body ], attr) ->
      Expr.App (Impl, [ Expr.mk_and ~loc [ cond; guard ]; body ], attr)
  | p -> Expr.mk_impl ~loc cond p

let check_errors ctx ~loc msg =
  Stmt.mk_const_spec_error (error_kind, loc, msg)
  ::
  (if is_true ctx.condition then []
   else
     [
       Stmt.mk_const_spec_error
         (Error.RelatedLoc, ctx.condition_loc, "This crash condition may not hold");
     ])

(** The crash parts of the loans of [f] that its holder has, but those [settled]: a set of
    keys, or a Boolean. *)
let owed ~loc (f : family) (settled : expr option) =
  let lent = var_expr f.lent in
  let cond k =
    Expr.mk_and ~loc
      (mem ~loc lent k
      :: Option.to_list (Option.map settled ~f:(fun s -> Expr.mk_not ~loc (mem ~loc s k)))
      )
  in
  match (f.key, f.known) with
  | Some key, Some keys ->
      (* A key equal to an earlier one owes no second part. *)
      let instance (earlier, parts) k =
        let distinct =
          List.map earlier ~f:(fun e -> Expr.mk_not ~loc (Expr.mk_eq ~loc k e))
        in
        let part =
          guard_part ~loc (Expr.mk_and ~loc (cond k :: distinct)) (subst_var key k f.part)
        in
        (k :: earlier, part :: parts)
      in
      let _, parts = List.fold keys ~init:([], []) ~f:instance in
      Expr.mk_and ~loc (List.rev parts)
  | Some key, None ->
      Expr.mk_binder ~loc ~typ:(Expr.to_type f.part) ~trigs:f.trigs Forall [ key ]
        (guard_part ~loc (cond (var_expr key)) f.part)
  | None, _ ->
      let cond =
        Expr.mk_and ~loc
          (lent :: Option.to_list (Option.map settled ~f:(Expr.mk_not ~loc)))
      in
      unless ~loc (Expr.mk_not ~loc cond) f.part

(** The check of the condition and of the crash parts of the loans of [families]. *)
let check ctx ~families ?settled ~loc msg =
  let errors =
    check_errors ctx ~loc msg
    @ List.map families ~f:(fun f ->
        Stmt.mk_const_spec_error
          (Error.RelatedLoc, f.loan_loc, "The crash part of this loan may not hold"))
  in
  let owed =
    match settled with
    | None -> List.map families ~f:(fun f -> owed ~loc f None)
    | Some settled ->
        List.map2_exn families settled ~f:(fun f settled -> owed ~loc f (Some settled))
  in
  let condition =
    match owed with
    | [] -> ctx.condition
    | owed when is_true ctx.condition -> Expr.mk_and ~loc owed
    | owed -> Expr.mk_and ~loc (ctx.condition :: owed)
  in
  Stmt.mk_assert_expr ~loc ~spec_error:errors condition

let point_msg = "A crash here may violate the crash condition"
let exit_msg = "A crash on return may violate the crash condition"

(** Declares a lemma that gives up [requires] and grants [ensures], with the formals
    [formals], for a check that runs it in a discarded branch. *)
let check_lemma ~loc ~(callee : Callable.call_decl) ~formals ~requires ~ensures :
    qual_ident Rewriter.t =
  let name = Ident.fresh_member loc (callee.call_decl_name.ident_name ^ "$crash") in
  let decl =
    Callable.mk_call_decl ~kind:Lemma ~name ~loc ~formals
      ~precond:(List.map requires ~f:(fun spec -> { spec with Stmt.spec_atomic = false }))
      ~postcond:(List.map ensures ~f:(fun spec -> { spec with Stmt.spec_atomic = false }))
      ~status:UserFree ()
  in
  Rewriter.introduce_typecheck_symbol' ~loc
    (Module.CallDef { call_decl = decl; call_def = ProcDef { proc_body = None } })

let disj_set = QualIdent.from_list [ Predefs.lib_ident; Ident.make Loc.dummy "DisjSet" 0 ]

(** For a keyed [token], of a type of an instance of [Library.DisjSet]: the constructor
    [set] of the instance, and the key type. *)
let keyed_token (token : expr) : (qual_ident * type_expr) option Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc token in
  let reified qi =
    let* resolved = Rewriter.resolve_and_find_opt ~read_only:true qi in
    Rewriter.Option.map resolved ~f:(fun (qi, symbol) ->
        let+ reified = Rewriter.Symbol.reify symbol in
        (qi, symbol, reified))
  in
  match Expr.to_type token |> Type.set_ghost false with
  | App (Var qi, [], _) when not (List.is_empty (QualIdent.path qi)) -> (
      let* inst = reified (QualIdent.pop qi) in
      match inst with
      | Some (_, symbol, _)
        when QualIdent.equal (Rewriter.Symbol.orig_qid symbol) disj_set -> (
          let* constr =
            reified (QualIdent.append (QualIdent.pop qi) (Ident.make loc "set" 0))
          in
          match constr with
          | Some (constr, _, Module.ConstrDef { constr_args = [ arg ]; _ }) -> (
              let+ arg_type = !Rewriter.expand_type_expr_ref arg.var_type in
              match Type.set_ghost false arg_type with
              | App (Map, [ key_type; _ ], _) -> Some (constr, key_type)
              | _ -> None)
          | _ -> Rewriter.return None)
      | _ -> Rewriter.return None)
  | _ -> Rewriter.return None

(** The fragment [set({key})] of the keyed [token] with the constructor [constr]. *)
let token_at ~loc (token : expr) (constr, key_type) (key : expr) : expr =
  let k = Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$key") key_type in
  let singleton =
    Expr.mk_binder ~loc
      ~typ:(Type.mk_set loc key_type |> Type.set_ghost true)
      Compr [ k ]
      (Expr.mk_eq ~loc (Expr.from_var_decl k) key)
  in
  Expr.mk_app ~loc ~typ:Type.perm Own
    [
      token; Expr.mk_app ~loc ~typ:(Expr.to_type token) (DataConstr constr) [ singleton ];
    ]

(** The full ownership of [token], a field location. *)
let token_assertion ~loc (token : expr) : expr =
  let value =
    Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$token") (Expr.to_type token)
  in
  Expr.mk_binder ~loc ~typ:Type.perm Exists [ value ]
    (Expr.mk_app ~loc ~typ:Type.perm Own [ token; Expr.from_var_decl value ])

type crash_from = {
  given : expr;
  granted : expr;
  opened : Callable.mask_entry list;
  settles : (int * Type.var_decl option * expr) list;
}
(** [crash from A] split: [A] with the token of each invariant's crash part added to it,
    [A] with each invariant replaced by its crash part, the invariants it opens, and the
    loans it settles, by the index of their family: the keys [j] with [c] for a settle
    [(i, Some j, c)], or the loan if [c] holds for [(i, None, c)]. *)

type crash_from_path = { guards : expr list; vars : Type.var_decl list; certain : bool }
(** Where an instance occurs in a [crash from]: the conditions and quantified variables
    around it, and whether giving up the assertion gives up the instance. *)

(** The declaration of [qi] if it is an invariant with a crash part. *)
let crash_invariant (qi : qual_ident) : Callable.call_decl option Rewriter.t =
  let open Rewriter.Syntax in
  let+ callee = find_callable qi in
  match callee with
  | Some { call_decl = { call_decl_kind = Invariant; _ } as decl; _ }
    when Option.is_some (crash_part decl) ->
      Some decl
  | _ -> None

let rec conjuncts (e : expr) =
  match e with Expr.App (And, es, _) -> List.concat_map es ~f:conjuncts | e -> [ e ]

(** The term [e] that a conjunct [x == e] or [e == x] of [conjs] fixes [x] to, if [e]
    mentions none of [outer]. *)
let fixed_by conjs ~(outer : QualIdentSet.t) (x : qual_ident) : expr option =
  let is_x = function Expr.App (Var qi, [], _) -> QualIdent.equal qi x | _ -> false in
  let free e = Set.is_empty (Set.inter (Expr.symbols e) outer) in
  List.find_map conjs ~f:(function
    | Expr.App (Eq, [ l; r ], _) when is_x l && free r -> Some r
    | App (Eq, [ l; r ], _) when is_x r && free l -> Some l
    | _ -> None)

let guarded (body : expr) =
  match body with
  | Expr.App (Impl, [ guard; inner ], _) -> (Some guard, inner)
  | inner -> (None, inner)

(** Whether [body] is a resource quantifier, maybe under a guard. *)
let nested_resources (body : expr) =
  match guarded body with
  | _, (Binder (Forall, _, _, _, _) as inner) ->
      Type.equal
        (Type.set_ghost false (Expr.to_type inner))
        (Type.set_ghost false Type.perm)
  | _ -> false

(** [forall outer :: g ==> forall inner :: h ==> P] as one quantifier over [inner], if [h]
    fixes each of [outer] by an equation. It may drop instances of [P] that the nested
    form has more than once. *)
let flatten ~loc (outer : Type.var_decl list) (body : expr) : expr option =
  let guard, inner = guarded body in
  match inner with
  | Expr.Binder (Forall, vars, trigs, App (Impl, [ h; p ], attr), battr) ->
      let outer_ids =
        Set.of_list
          (module QualIdent)
          (List.map outer ~f:(fun var -> QualIdent.from_ident var.Type.var_name))
      in
      let conjs = conjuncts h in
      let open Option.Let_syntax in
      let%map subst =
        List.fold outer
          ~init:(Some (Map.empty (module QualIdent)))
          ~f:(fun acc var ->
            let%bind acc = acc in
            let x = QualIdent.from_ident var.Type.var_name in
            let%map e = fixed_by conjs ~outer:outer_ids x in
            Map.set acc ~key:x ~data:e)
      in
      let cond = Expr.mk_and ~loc (Option.to_list guard @ [ h ]) in
      let cond = Expr.alpha_renaming cond subst in
      let p = Expr.alpha_renaming p subst in
      Expr.Binder (Forall, vars, trigs, App (Impl, [ cond; p ], attr), battr)
  | _ -> None

(** [D(key)] of the keyed crash part [forall k :: D(k)]. *)
let part_at ~loc (part : expr) (key : expr) : expr =
  match part with
  | Binder (Forall, [ vd ], _, body, _) ->
      Expr.alpha_renaming body
        (Map.singleton (module QualIdent) (QualIdent.from_ident vd.var_name) key)
  | _ -> Error.internal_error loc "A keyed crash part is no quantifier over the key"

(** The arguments of the loans of [f] at the key [k] are [args]. *)
let family_args_are ~loc (f : family) (k : expr option) (args : expr list) =
  let at e = match (f.key, k) with Some key, Some k -> subst_var key k e | _ -> e in
  Expr.mk_and ~loc (List.map2_exn f.args args ~f:(fun fa a -> Expr.mk_eq ~loc (at fa) a))

(** The crash part of an instance [qi(args)], or with [at] its part at that key, that the
    code holds the loans of [families] of: the part away from the lent keys, and the loans
    it settles. *)
let unlent_part ~loc ~(path : crash_from_path) ?(at : expr option)
    (families : family list) (qi : qual_ident) (args : expr list) (part : expr) :
    expr * (int * Type.var_decl option * expr) list =
  let matching =
    List.filter_mapi families ~f:(fun i (f : family) ->
        if QualIdent.equal f.inv qi then Some (i, f) else None)
  in
  let keyed, whole = List.partition_tf matching ~f:(fun (_, f) -> Option.is_some f.key) in
  let part =
    match (keyed, part) with
    | [], part -> part
    | keyed, Binder (Forall, [ vd ], trgs, body, attr) ->
        (* A fresh key, which the families' arguments cannot capture. *)
        let fresh = { vd with var_name = Ident.fresh loc (Ident.name vd.var_name) } in
        let k = var_expr fresh in
        let rename = subst_var vd k in
        let body = rename body in
        let trgs = List.map trgs ~f:(List.map ~f:rename) in
        let lent =
          Expr.mk_or ~loc
            (List.map keyed ~f:(fun (_, f) ->
                 Expr.mk_and ~loc
                   [ mem ~loc (var_expr f.lent) k; family_args_are ~loc f (Some k) args ]))
        in
        let body =
          match body with
          | App (Impl, [ guard; body ], battr) ->
              Expr.App (Impl, [ guard; unless ~loc lent body ], battr)
          | body -> unless ~loc lent body
        in
        Binder (Forall, [ fresh ], trgs, body, attr)
    | _ ->
        Error.internal_error loc "A crash part lent by key is no quantifier over the key"
  in
  let part = Option.value_map at ~default:part ~f:(part_at ~loc part) in
  let part =
    match whole with
    | [] -> part
    | whole ->
        unless ~loc
          (Expr.mk_or ~loc
             (List.map whole ~f:(fun (_, f) ->
                  Expr.mk_and ~loc [ var_expr f.lent; family_args_are ~loc f None args ])))
          part
  in
  let settles =
    if not path.certain then []
    else
      List.map matching ~f:(fun (i, f) ->
          let exists cond =
            match path.vars with
            | [] -> cond
            | vars -> Expr.mk_binder ~loc Exists vars cond
          in
          match f.key with
          | Some key ->
              let j = fresh_var ~loc "$key" key.var_type in
              let k = var_expr j in
              let at_key =
                Option.value_map at ~default:[] ~f:(fun at -> [ Expr.mk_eq ~loc k at ])
              in
              ( i,
                Some j,
                exists
                  (Expr.mk_and ~loc
                     (List.rev path.guards @ at_key
                     @ [ family_args_are ~loc f (Some k) args ])) )
          | None ->
              ( i,
                None,
                exists
                  (Expr.mk_and ~loc
                     (List.rev path.guards @ [ family_args_are ~loc f None args ])) ))
  in
  (part, settles)

(** [crash from] of the instance [inst], [qi(args)], of the invariant [decl], or with
    [key] of its keyed part at [key]. *)
let instance_parts ~loc ~families ~path ?key decl qi args (inst : expr) :
    crash_from Rewriter.t =
  let open Rewriter.Syntax in
  let part, token = Option.value_exn (crash_part decl) in
  let subst =
    List.fold2_exn decl.call_decl_formals args
      ~init:(Map.empty (module QualIdent))
      ~f:(fun map formal arg ->
        Map.set map ~key:(QualIdent.from_ident formal.Type.var_name) ~data:arg)
  in
  let token = Expr.alpha_renaming token subst in
  let* keyed = keyed_token token in
  let token =
    match (keyed, key) with
    | None, None -> token_assertion ~loc token
    | Some keyed, Some key -> token_at ~loc token keyed key
    | Some _, None ->
        Error.type_error loc
          "crash from of an invariant whose crash part is keyed needs the key: I(args)[k]"
    | None, Some _ -> Error.internal_error loc "A crash key of a part that is not keyed"
  in
  let bound =
    List.map path.vars ~f:(fun var -> var.Type.var_name) |> Set.of_list (module Ident)
  in
  let mentions_bound arg =
    Set.exists (Expr.symbols arg) ~f:(fun qi ->
        QualIdent.is_local qi && Set.mem bound (QualIdent.unqualify qi))
  in
  (* An instance that depends on a bound variable opens every instance. *)
  let prefix = if List.exists args ~f:mentions_bound then [] else args in
  let granted, settles =
    unlent_part ~loc ~path ?at:key families qi args
      (Expr.alpha_renaming part.spec_form subst)
  in
  Rewriter.return
    {
      given = Expr.mk_and ~loc [ inst; token ];
      granted;
      opened = [ Callable.invariant_mask_entry qi prefix ];
      settles;
    }

(** Splits the assertion [e] of a [crash from] in code that holds the loans of [families].
    Its invariants occur positively: a condition is pure. A loan of an instance it gives
    up is settled: the loan's part, which the code holds, is the instance's at the lent
    key, which the crash part it grants leaves out. *)
let rec split_crash_from ~(families : family list) ~(path : crash_from_path) (e : expr) :
    crash_from Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc e in
  let split ?(path = path) e = split_crash_from ~families ~path e in
  let leaf = { given = e; granted = e; opened = []; settles = [] } in
  let both p1 p2 =
    {
      given = p1.given;
      granted = p1.granted;
      opened = p1.opened @ p2.opened;
      settles = p1.settles @ p2.settles;
    }
  in
  let* invariant =
    match e with
    | App (Var qi, _, _) | App (ExprExt CrashKey, [ App (Var qi, _, _); _ ], _) ->
        crash_invariant qi
    | _ -> Rewriter.return None
  in
  match (invariant, e) with
  | Some decl, App (Var qi, args, _) -> instance_parts ~loc ~families ~path decl qi args e
  | Some decl, App (ExprExt CrashKey, [ (App (Var qi, args, _) as inst); key ], _) ->
      instance_parts ~loc ~families ~path ~key decl qi args inst
  | _, App (((And | Or) as op), es, attr) ->
      let path = { path with certain = (path.certain && Poly.(op = And)) } in
      let+ parts = Rewriter.List.map es ~f:(split ~path) in
      {
        given = App (op, List.map parts ~f:(fun p -> p.given), attr);
        granted = App (op, List.map parts ~f:(fun p -> p.granted), attr);
        opened = List.concat_map parts ~f:(fun p -> p.opened);
        settles = List.concat_map parts ~f:(fun p -> p.settles);
      }
  | _, App (Impl, [ guard; body ], attr) ->
      let+ body = split ~path:{ path with guards = guard :: path.guards } body in
      {
        body with
        given = App (Impl, [ guard; body.given ], attr);
        granted = App (Impl, [ guard; body.granted ], attr);
      }
  | _, App (Ite, [ cond; e1; e2 ], attr) ->
      let+ p1 = split ~path:{ path with guards = cond :: path.guards } e1
      and+ p2 =
        split ~path:{ path with guards = Expr.mk_not ~loc cond :: path.guards } e2
      in
      {
        (both p1 p2) with
        given = App (Ite, [ cond; p1.given; p2.given ], attr);
        granted = App (Ite, [ cond; p1.granted; p2.granted ], attr);
      }
  | _, Binder (((Forall | Exists) as kind), vars, trigs, body, attr) ->
      let path =
        match kind with
        | Forall -> { path with vars = path.vars @ vars }
        | _ -> { path with vars = path.vars @ vars; certain = false }
      in
      let+ body = split ~path body in
      let flat = match kind with Forall -> flatten ~loc vars body.granted | _ -> None in
      let granted =
        match flat with
        | Some granted -> granted
        | None when nested_resources body.granted ->
            Error.type_error loc
              "crash from cannot merge this quantifier into the one of the crash part, \
               whose guard must fix each variable of this one by an equation"
        | None -> Binder (kind, vars, trigs, body.granted, attr)
      in
      { body with given = Binder (kind, vars, trigs, body.given, attr); granted }
  | _ -> Rewriter.return leaf

(** [split_crash_from] at the top: the assertion must name an invariant. *)
let crash_from_parts ?(families = []) (e : expr) : crash_from Rewriter.t =
  let open Rewriter.Syntax in
  let path = { guards = []; vars = []; certain = true } in
  let* parts = split_crash_from ~families ~path e in
  if List.is_empty parts.opened then
    Error.type_error (Expr.to_loc e) "crash from needs an invariant with a crash part"
  else Rewriter.return parts

(** The free local variables of [e], with their types. *)
let free_locals (e : expr) : Type.var_decl list =
  let free = Set.filter (Expr.symbols e) ~f:QualIdent.is_local in
  let rec collect acc = function
    | Expr.App (Var qi, [], attr) when Set.mem free qi && not (Map.mem acc qi) ->
        Map.set acc ~key:qi ~data:attr.Expr.expr_type
    | App (_, es, _) -> List.fold es ~init:acc ~f:collect
    | Binder (_, _, _, body, _) -> collect acc body
  in
  collect (Map.empty (module QualIdent)) e
  |> Map.to_alist
  |> List.map ~f:(fun (qi, typ) ->
      Type.mk_var_decl ~loc:(Expr.to_loc e) (QualIdent.unqualify qi) typ)

(** A lemma that opens the invariants of [crash from e], gives up them and the tokens of
    their crash parts, and grants the parts. As an opening, its calls are checked against
    the mask: the code, or a caller, cannot have the invariants open. *)
let crash_from_lemma ~loc ~families ?point (e : expr) :
    (qual_ident * expr list * (int * Type.var_decl option * expr) list) Rewriter.t =
  let open Rewriter.Syntax in
  let* { given; granted; opened; settles } = crash_from_parts ~families e in
  let formals = free_locals (Expr.mk_and ~loc [ given; granted ]) in
  let error msg =
    Stmt.mk_const_spec_error (error_kind, loc, msg)
    :: Option.value_map point ~default:[] ~f:(fun point -> [ default_point point ])
  in
  let requires =
    [
      Stmt.mk_spec
        ~spec_error:
          (error "An invariant here, or the token of its crash part, may not be held")
        given;
    ]
  in
  let bound = Callable.{ bound_kind = Opens; bound_entries = opened; bound_loc = loc } in
  let first = Callable.mask_head_name (fst (List.hd_exn opened)) in
  let name =
    Ident.fresh_member loc (Ident.name (QualIdent.unqualify first) ^ "$crash_from")
  in
  let lemma =
    Callable.mk_call_decl ~kind:Lemma ~name ~loc ~formals ~precond:requires
      ~postcond:[ Stmt.mk_spec granted ]
      ~status:UserFree ~bound ()
  in
  let+ lemma =
    Rewriter.introduce_typecheck_symbol' ~loc
      (Module.CallDef { call_decl = lemma; call_def = ProcDef { proc_body = None } })
  in
  (lemma, List.map formals ~f:Expr.from_var_decl, settles)

(** Replaces each [crash from] in a crash proof by a call of its lemma, and records the
    loans it settles in the variables [settled], one for each of the [families]. *)
let rec lower_crash_from ~families ~(settled : Type.var_decl list) ?point (stmt : Stmt.t)
    : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let lower_crash_from = lower_crash_from ~families ~settled ?point in
  let loc = stmt.stmt_loc in
  match stmt.stmt_desc with
  | StmtExt (CrashFrom e) ->
      let+ lemma, args, settles = crash_from_lemma ~loc ~families ?point e in
      let settle (i, key, cond) =
        let var = List.nth_exn settled i in
        let value =
          match key with
          | Some j ->
              set_compr ~loc j
                (Expr.mk_or ~loc [ mem ~loc (var_expr var) (var_expr j); cond ])
          | None -> Expr.mk_or ~loc [ var_expr var; cond ]
        in
        Stmt.mk_assign ~loc [ QualIdent.from_ident var.Type.var_name ] value
      in
      Stmt.mk_block_stmt ~loc
        (Stmt.mk_call ~loc lemma args ~is_spawn:false :: List.map settles ~f:settle)
  | Block block ->
      let+ block_body = Rewriter.List.map block.block_body ~f:lower_crash_from in
      { stmt with stmt_desc = Block { block with block_body } }
  | Cond cond ->
      let+ cond_then = lower_crash_from cond.cond_then
      and+ cond_else = lower_crash_from cond.cond_else in
      { stmt with stmt_desc = Cond { cond with cond_then; cond_else } }
  | _ -> Rewriter.return stmt

(** Checks the caller's crash condition in a branch that runs [stmts] and then ends. *)
let discarded ctx ~families ~loc ?(proof : proof option) (stmts : Stmt.t list) msg :
    Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let fresh name typ =
    let var = fresh_var ~loc name typ in
    let+ () =
      Rewriter.introduce_symbol
        (Module.VarDef { var_decl = var; var_init = None; var_is_free = NotFree })
    in
    var
  in
  (* The loans a crash proof settles: of each family, a set of keys or a Boolean. *)
  let* settled =
    Rewriter.List.map families ~f:(fun (f : family) ->
        fresh "$settled"
          (Option.value_map f.key ~default:Type.bool ~f:(fun key ->
               set_type ~loc key.var_type)))
  in
  (* A proof's assertions get their errors here: the pass that gives them to the body's
     does not reach into a [crash with]. A default proof's are related to the point. *)
  let lower ?point stmt =
    let* stmt = lower_crash_from ~families ~settled ?point stmt in
    Elaboration.rewrite_stmt_error_msg ctx.decl.call_decl_name stmt
  in
  let* stmts = Rewriter.List.map stmts ~f:lower in
  let* proof =
    Rewriter.Option.map proof ~f:(fun { proof_stmt; default_at = at } ->
        let* proof_stmt = lower ?point:at proof_stmt in
        match at with
        | None -> Rewriter.return proof_stmt
        | Some loc -> default_at ~loc proof_stmt)
  in
  let stmts = stmts @ Option.to_list proof in
  let+ nondet = fresh "$crash" Type.bool in
  let unsettled =
    List.map2_exn families settled ~f:(fun (f : family) var ->
        let none =
          match f.key with
          | Some key ->
              set_compr ~loc
                (fresh_var ~loc "$key" key.var_type)
                (Expr.mk_bool ~loc false)
          | None -> Expr.mk_bool ~loc false
        in
        Stmt.mk_assign ~loc ~is_init:true [ QualIdent.from_ident var.Type.var_name ] none)
  in
  let settled = List.map settled ~f:Expr.from_var_decl in
  Stmt.mk_block_stmt ~loc ~kind:Ghost
    [
      Stmt.mk_havoc ~loc ~is_init:true (QualIdent.from_ident nondet.var_name);
      Stmt.mk_cond ~loc
        (Some (Expr.from_var_decl nondet))
        (Stmt.mk_block_stmt ~loc
           (unsettled @ stmts
           @ [
               check ctx ~families ~settled ~loc msg;
               Stmt.mk_assume_expr ~loc (Expr.mk_bool ~loc false);
             ]))
        (Stmt.mk_block_stmt ~loc []);
    ]

(** [F ∗ C' ⊢ C]: the frame of a call together with the callee's crash condition entails
    the caller's, checked in a branch that runs [lemma], which gives up the callee's
    precondition and grants its crash condition. *)
let frame_check ctx ~families ~loc (lemma : qual_ident) (call : Stmt.call_desc) ~args
    ~implicit ~proof msg : Stmt.t Rewriter.t =
  let call_stmt : Stmt.t =
    {
      stmt_desc =
        Basic
          (Call
             {
               call with
               call_name = lemma;
               call_args = args;
               call_lhs = [];
               call_implicit_args = implicit;
               call_is_spawn = false;
               call_is_init = false;
             });
      stmt_loc = loc;
    }
  in
  discarded ctx ~families ~loc ?proof [ call_stmt ] msg

(** A crash point: the check, after the pending proof if there is one. *)
let point ctx state ~loc msg : (Stmt.t * state) Rewriter.t =
  let open Rewriter.Syntax in
  let families = held state in
  match state.proof with
  | Some proof when trivial ctx families ->
      Error.type_error proof.stmt_loc
        "A crash proof needs a procedure with a crash condition or a loan"
  | None when trivial ctx families -> Rewriter.return (Stmt.mk_block_stmt ~loc [], state)
  | proof -> (
      match proof_at ctx ~loc proof with
      | None -> Rewriter.return (check ctx ~families ~loc msg, state)
      | proof ->
          let+ stmt = discarded ctx ~families ~loc ?proof [] msg in
          ( stmt,
            {
              state with
              proof = None;
              default_used = state.default_used || is_default proof;
            } ))

let unconsumed_proof (proof : Stmt.t) =
  Error.type_error proof.stmt_loc "No crash point follows this proof"

(** Whether the callee's crash condition, instantiated with the call's arguments, is the
    caller's: then the call-site check holds trivially. *)
let same_condition ctx (callee : Callable.call_decl) (call : Stmt.call_desc) =
  let formals = callee.call_decl_formals in
  List.is_empty (Stmt.given_implicit_args call)
  && List.length formals = List.length call.call_args
  &&
  let subst =
    List.fold2_exn formals call.call_args
      ~init:(Map.empty (module QualIdent))
      ~f:(fun map formal arg ->
        Map.set map ~key:(QualIdent.from_ident formal.Type.var_name) ~data:arg)
  in
  match crash_specs callee with
  | [] -> false
  | specs ->
      let callee_condition =
        Expr.mk_and
          (List.map specs ~f:(fun spec -> Expr.alpha_renaming spec.Stmt.spec_form subst))
      in
      Expr.alpha_equal callee_condition ctx.source_condition

let call_msg = "A crash while this call runs may violate the crash condition"
let loop_msg = "A crash while this loop runs may violate the crash condition"
let call_committed_msg = "A crash after this call commits may violate the crash condition"

let unsupported_region_call loc =
  Error.unsupported_error loc
    "A call to a procedure whose crash behavior matters is not supported yet while an \
     invariant or atomic update is open"

(** Whether the lent flag [flag] lends key by key. *)
let keyed_flag (flag : expr) =
  match Expr.to_type flag |> Type.set_ghost false with
  | App (Map, _, _) -> true
  | _ -> false

(** The invariant [inv(args)] of a loan, with its declaration. *)
let loan_invariant ~loc (e : expr) :
    (qual_ident * expr list * Callable.call_decl) Rewriter.t =
  let open Rewriter.Syntax in
  match e with
  | App (Var inv, args, _) -> (
      let+ callee = find_callable inv in
      match callee with
      | Some { call_decl; _ } when Option.is_some (lent_flag call_decl) ->
          (inv, args, call_decl)
      | _ -> Error.internal_error loc "A loan names no invariant whose crash part is lent"
      )
  | _ -> Error.internal_error loc "A loan names no invariant whose crash part is lent"

let formals_map (decl : Callable.call_decl) args =
  List.fold2_exn decl.call_decl_formals args
    ~init:(Map.empty (module QualIdent))
    ~f:(fun map formal arg ->
      Map.set map ~key:(QualIdent.from_ident formal.Type.var_name) ~data:arg)

let loan_error ~loc msg = [ Stmt.mk_const_spec_error (error_kind, loc, msg) ]

type keys = Whole | One of expr | Keys of expr

type loan = {
  l_inv : qual_ident;
  l_decl : Callable.call_decl;
  l_key : Type.var_decl option;
  l_args : expr list;
  l_keys : keys;
  l_loc : location;
}
(** Loans of the crash parts of [l_inv(l_args)] at the keys [l_key] in [l_keys], one key
    or those with a condition, with [l_args] over [l_key]; or of the crash part of
    [l_inv(l_args)] if it is lent as a whole. *)

let make_loan ~loc (r : loan_ref) : loan Rewriter.t =
  let open Rewriter.Syntax in
  let+ inv, args, decl = loan_invariant ~loc r.instance in
  let key_type () =
    match Expr.to_type (Option.value_exn (lent_flag decl)) |> Type.set_ghost false with
    | App (Map, [ key_type; _ ], _) -> key_type
    | _ -> Error.internal_error loc "A loan by key of a part not lent by key"
  in
  let key, keys =
    match (r.over, r.key) with
    | Some (k, cond), Some _ -> (Some k, Keys cond)
    | None, Some key -> (Some (fresh_var ~loc "$key" (key_type ())), One key)
    | None, None -> (None, Whole)
    | Some _, None -> Error.internal_error loc "A loan over keys without a key"
  in
  { l_inv = inv; l_decl = decl; l_key = key; l_args = args; l_keys = keys; l_loc = loc }

(** The variables that [l] depends on. *)
let loan_vars (l : loan) =
  let keys =
    match (l.l_keys, l.l_key) with
    | Whole, _ -> []
    | One key, _ -> [ key ]
    | Keys cond, Some k -> [ Expr.mk_binder Exists [ k ] cond ]
    | Keys cond, None -> [ cond ]
  in
  let args =
    match l.l_key with
    | Some k ->
        List.map l.l_args ~f:(fun a -> Expr.mk_binder Exists [ k ] (Expr.mk_eq a a))
    | None -> l.l_args
  in
  Set.union_list (module Ident) (List.map (keys @ args) ~f:Expr.local_vars)

(** Whether [l] lends the key [j]. *)
let in_loan ~loc (l : loan) (j : expr) =
  match (l.l_keys, l.l_key) with
  | Whole, _ | _, None -> Expr.mk_bool ~loc true
  | One key, Some _ -> Expr.mk_eq ~loc j key
  | Keys cond, Some k -> subst_var k j cond

(** The arguments of [l] at the key [j]. *)
let loan_args (l : loan) (j : expr option) =
  match (l.l_key, j) with
  | Some k, Some j -> List.map l.l_args ~f:(subst_var k j)
  | _ -> l.l_args

let same_keying (f : family) (l : loan) =
  QualIdent.equal f.inv l.l_inv
  && Bool.equal (Option.is_some f.key) (Option.is_some l.l_key)

(** Whether [l]'s loans are of the family [f] as written. *)
let same_family (f : family) (l : loan) =
  same_keying f l
  && List.equal Expr.alpha_equal f.args (loan_args l (Option.map f.key ~f:var_expr))

(** The arguments of [f] and [l] agree at the key [j]: none as written. *)
let args_agree ~loc (f : family) (l : loan) (j : expr option) =
  if same_family f l then [] else [ family_args_are ~loc f j (loan_args l j) ]

let new_family ~loc (l : loan) : family Rewriter.t =
  let open Rewriter.Syntax in
  let key = Option.map l.l_key ~f:(fun k -> fresh_var ~loc "$key" k.var_type) in
  let args = loan_args l (Option.map key ~f:var_expr) in
  let part, _ = Option.value_exn (crash_part l.l_decl) in
  (* Inline predicates are expanded while the key is bound, at the arguments' key. *)
  let part = Expr.alpha_renaming part.spec_form (formals_map l.l_decl args) in
  let part =
    match (key, part) with
    | Some key, Binder (Forall, [ vd ], trigs, body, attr) ->
        let rename = subst_var vd (var_expr key) in
        Expr.Binder
          (Forall, [ key ], List.map trigs ~f:(List.map ~f:rename), rename body, attr)
    | _, part -> part
  in
  let* part = Elaboration.rewrite_inline_preds_expr (Set.empty (module QualIdent)) part in
  let part, trigs =
    match (key, part) with
    | Some _, Binder (Forall, [ _ ], trigs, body, _) -> (body, trigs)
    | Some _, _ ->
        Error.internal_error loc "A crash part lent by key is no quantifier over the key"
    | None, part -> (part, [])
  in
  let lent =
    fresh_var ~loc "$lent"
      (Option.value_map key ~default:Type.bool ~f:(fun key -> set_type ~loc key.var_type))
  in
  let+ () =
    Rewriter.introduce_symbol
      (Module.VarDef { var_decl = lent; var_init = None; var_is_free = NotFree })
  in
  { inv = l.l_inv; key; args; part; trigs; lent; loan_loc = loc; known = None }

(** The family's initial loans: none. *)
let no_loans ~loc (f : family) : Stmt.t =
  let none =
    match f.key with
    | Some key ->
        set_compr ~loc (fresh_var ~loc "$key" key.var_type) (Expr.mk_bool ~loc false)
    | None -> Expr.mk_bool ~loc false
  in
  Stmt.mk_assign ~loc ~is_init:true [ QualIdent.from_ident f.lent.var_name ] none

let assign_lent ~loc (f : family) value =
  Stmt.mk_assign ~loc [ QualIdent.from_ident f.lent.var_name ] value

(** Whether [e] keeps its value: it reads no heap, and no variable among [assigned], all
    that the procedure assigns after their declarations. *)
let stable ~assigned (e : expr) =
  let rec reads_heap = function
    | Expr.App ((Read | ExprExt _), _, _) -> true
    | App (_, es, _) -> List.exists es ~f:reads_heap
    | Binder (_, _, _, body, _) -> reads_heap body
  in
  (not (reads_heap e)) && Set.are_disjoint (Expr.local_vars e) assigned

(** The key of the loans [l], if they are of one key at most, [true] for a whole loan;
    [exact] if they must be of one key. Only a stable key counts. *)
let single_key ~loc ~assigned ~exact (l : loan) : expr option =
  let key =
    match (l.l_keys, l.l_key) with
    | Whole, _ -> Some (Expr.mk_bool ~loc true)
    | One key, _ -> Some key
    | Keys cond, Some k -> (
        let kq = QualIdent.from_ident k.var_name in
        let conjs = conjuncts cond in
        match fixed_by conjs ~outer:(Set.singleton (module QualIdent) kq) kq with
        | Some e when (not exact) || List.length conjs = 1 -> Some e
        | _ -> None)
    | Keys _, None -> None
  in
  Option.filter key ~f:(stable ~assigned)

(** The key [e] of loans [l] of one key at most: the key, or the term that a conjunct
    [k == e] of their condition fixes [k] to; and the other conjuncts at [e]. *)
let point_key (l : loan) : (expr * expr list) option =
  match (l.l_keys, l.l_key) with
  | One key, _ -> Some (key, [])
  | Keys cond, Some k ->
      let kq = QualIdent.from_ident k.var_name in
      let outer = Set.singleton (module QualIdent) kq in
      let conjs = conjuncts cond in
      let at e c =
        ( e,
          List.filter_map conjs ~f:(fun c' ->
              Option.some_if (not (phys_equal c c')) (subst_var k e c')) )
      in
      List.find_map conjs ~f:(fun c ->
          Option.map (fixed_by [ c ] ~outer kq) ~f:(fun e -> at e c))
  | _ -> None

(** Gives the code the loans [l]: they join their family. *)
let give ~loc ~assigned state (l : loan) : (Stmt.t * state) Rewriter.t =
  let open Rewriter.Syntax in
  let+ f, families, fresh =
    match List.find state.families ~f:(fun f -> same_family f l) with
    | Some f -> Rewriter.return (f, state.families, false)
    | None ->
        let+ f = new_family ~loc l in
        (f, state.families @ [ f ], true)
  in
  let key = single_key ~loc ~assigned ~exact:false l in
  let before = if fresh && Set.mem state.loop_invs f.inv then None else bound state f in
  let add ks k = if List.mem ks k ~equal:Expr.alpha_equal then ks else k :: ks in
  let after = Option.both before key |> Option.map ~f:(fun (ks, k) -> add ks k) in
  let lent = var_expr f.lent in
  let value =
    match (l.l_keys, point_key l, f.key) with
    | Whole, _, _ | _, _, None -> Expr.mk_bool ~loc true
    | _, Some (e, rest), Some _ ->
        (* A store, not a comprehension, which the solver may not instantiate. *)
        let added =
          match rest with
          | [] -> Expr.mk_bool ~loc true
          | _ -> Expr.mk_or ~loc [ mem ~loc lent e; Expr.mk_and ~loc rest ]
        in
        Expr.mk_mapupdate ~loc lent e added
    | _, None, Some key ->
        let j = fresh_var ~loc "$key" key.var_type in
        set_compr ~loc j
          (Expr.mk_or ~loc [ mem ~loc lent (var_expr j); in_loan ~loc l (var_expr j) ])
  in
  ( assign_lent ~loc f value,
    {
      state with
      families;
      bounds = Map.set state.bounds ~key:f.lent.var_name ~data:after;
      changed = Set.add state.changed f.lent.var_name;
    } )

(** A trigger of a quantifier guarded by [cond]: its first conjunct that is an application
    of a function or a map, maybe negated. *)
let cond_trigs (cond : expr) =
  List.find_map (conjuncts cond) ~f:(fun c ->
      let c = match c with App (Not, [ c ], _) -> c | c -> c in
      match c with App ((Var _ | MapLookUp), _ :: _, _) -> Some [ [ c ] ] | _ -> None)
  |> Option.value ~default:[]

(** The families of [families] that may hold [l]'s loans. *)
let candidates ~loc (families : family list) (l : loan) =
  match List.filter families ~f:(fun f -> same_keying f l) with
  | [] ->
      Error.type_error loc
        (Printf.sprintf !"No loan of %{QualIdent#user} is outstanding here" l.l_inv)
  | cands -> cands

(** The code holds the loans [l] in the families [cands]. *)
let holds ~loc (cands : family list) (l : loan) : expr =
  let held_at j =
    Expr.mk_or ~loc
      (List.map cands ~f:(fun f ->
           Expr.mk_and ~loc
             ((match j with
              | Some j -> mem ~loc (var_expr f.lent) j
              | None -> var_expr f.lent)
             :: args_agree ~loc f l j)))
  in
  match (l.l_keys, l.l_key) with
  | Whole, _ | _, None -> held_at None
  | One key, Some _ -> held_at (Some key)
  | Keys cond, Some k -> (
      let kq = QualIdent.from_ident k.var_name in
      (* One point: a conjunct [k == e] fixes the key. *)
      match fixed_by (conjuncts cond) ~outer:(Set.singleton (module QualIdent) kq) kq with
      | Some e -> Expr.mk_impl ~loc (subst_var k e cond) (held_at (Some e))
      | None ->
          let k_expr = var_expr k in
          let trigs =
            cond_trigs cond
            @ List.map cands ~f:(fun f -> [ mem ~loc (var_expr f.lent) k_expr ])
          in
          Expr.mk_binder ~loc ~trigs Forall [ k ]
            (Expr.mk_impl ~loc cond (held_at (Some k_expr))))

(** Takes the loans [l] from the code. *)
let take ~loc ~assigned state (l : loan) : (Stmt.t list * state) Rewriter.t =
  let cands = candidates ~loc state.families l in
  let assertion =
    Stmt.mk_assert_expr ~loc
      ~spec_error:(loan_error ~loc "This loan may not be outstanding here")
      (holds ~loc cands l)
  in
  let update (f : family) =
    let lent = var_expr f.lent in
    match (l.l_keys, point_key l, f.key) with
    | Whole, _, _ | _, _, None ->
        assign_lent ~loc f
          (Expr.mk_and ~loc
             [ lent; Expr.mk_not ~loc (Expr.mk_and ~loc (args_agree ~loc f l None)) ])
    | _, Some (e, rest), Some _ ->
        let taken =
          match rest @ args_agree ~loc f l (Some e) with
          | [] -> Expr.mk_bool ~loc false
          | cs ->
              Expr.mk_and ~loc [ mem ~loc lent e; Expr.mk_not ~loc (Expr.mk_and ~loc cs) ]
        in
        assign_lent ~loc f (Expr.mk_mapupdate ~loc lent e taken)
    | _, None, Some key ->
        let jv = fresh_var ~loc "$key" key.var_type in
        let j = var_expr jv in
        set_compr ~loc jv
          (Expr.mk_and ~loc
             [
               mem ~loc lent j;
               Expr.mk_not ~loc
                 (Expr.mk_and ~loc (in_loan ~loc l j :: args_agree ~loc f l (Some j)));
             ])
        |> assign_lent ~loc f
  in
  (* Only a loan of the same family at the same key leaves the bound. *)
  let key = single_key ~loc ~assigned ~exact:true l in
  let shrink bounds (f : family) =
    match (bound state f, key) with
    | Some ks, Some key when same_family f l ->
        let ks = List.filter ks ~f:(fun k -> not (Expr.alpha_equal k key)) in
        Map.set bounds ~key:f.lent.var_name ~data:(Some ks)
    | _ -> bounds
  in
  Rewriter.return
    ( assertion :: List.map cands ~f:update,
      {
        state with
        bounds = List.fold cands ~init:state.bounds ~f:shrink;
        changed =
          List.fold cands ~init:state.changed ~f:(fun acc f ->
              Set.add acc f.lent.var_name);
      } )

(** The loans of [families] are those [declared]: the loans of the families that may hold
    some, [held], are declared, and each declared loan is held. [undeclared] is the error
    of a family's loan that is not. *)
let declared_loans ~loc ~undeclared ~(held : family list) (families : family list)
    (declared : loan list) : (expr * (qual_ident -> Loc.t -> Error.t) list) list =
  let covered (f : family) =
    let ds = List.filter declared ~f:(fun d -> same_keying f d) in
    let declared_at j =
      Expr.mk_or ~loc
        (List.map ds ~f:(fun d ->
             Expr.mk_and ~loc
               ((match j with
                | Some j -> in_loan ~loc d j
                | None -> Expr.mk_bool ~loc true)
               :: args_agree ~loc f d j)))
    in
    let e =
      match f.key with
      | Some key ->
          let jv = fresh_var ~loc "$key" key.var_type in
          let j = var_expr jv in
          Expr.mk_binder ~loc
            ~trigs:[ [ mem ~loc (var_expr f.lent) j ] ]
            Forall [ jv ]
            (Expr.mk_impl ~loc (mem ~loc (var_expr f.lent) j) (declared_at (Some j)))
      | None -> Expr.mk_impl ~loc (var_expr f.lent) (declared_at None)
    in
    (e, loan_error ~loc:f.loan_loc undeclared)
  in
  let complete (d : loan) =
    ( holds ~loc (candidates ~loc:d.l_loc families d) d,
      loan_error ~loc "A loan declared with lends may not be outstanding here" )
  in
  List.map held ~f:covered @ List.map declared ~f:complete

(** The lowering of [lend] or [repay]: the lent flag of the invariant of [r], open here,
    is set or cleared, at the key of [r] if it has one, or at the keys of its condition;
    and the variables the lowering needs. Lending needs the flag clear; repaying, a loan,
    which only the flag's being set allows. *)
let flip_flag ~loc (r : loan_ref) ~from : (Stmt.t * Type.var_decl list) Rewriter.t =
  let open Rewriter.Syntax in
  let+ _, args, decl = loan_invariant ~loc r.instance in
  let flag =
    Expr.alpha_renaming (Option.value_exn (lent_flag decl)) (formals_map decl args)
  in
  let lent_already =
    loan_error ~loc "The crash part of this invariant may be lent already"
  in
  match (flag, r.key) with
  | App (Read, [ target; App (Var field, [], _) ], _), Some key ->
      let typ = Expr.to_type flag |> Type.set_ghost true in
      let value = Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$lent") typ in
      let current = Expr.from_var_decl value in
      let read =
        Stmt.mk_field_read ~loc (QualIdent.from_ident value.var_name) field target
      in
      let set = Expr.mk_bool ~loc (not from) in
      (* The check that the flags are clear, and the flags after. *)
      let was_clear, flipped =
        match r.over with
        | None ->
            ( Expr.mk_not ~loc (Expr.mk_maplookup ~loc current key),
              Expr.mk_mapupdate ~loc current key set )
        | Some (k, cond) ->
            if Set.mem (Expr.local_vars target) k.var_name then
              Error.unsupported_error loc
                "A lend or repay statement over keys needs one invariant instance for \
                 all keys";
            let at_k = Expr.mk_maplookup ~loc current (Expr.from_var_decl k) in
            ( Expr.mk_binder ~loc ~trigs:[ [ at_k ] ] Forall [ k ]
                (Expr.mk_impl ~loc cond (Expr.mk_not ~loc at_k)),
              Expr.mk_binder ~loc ~typ Compr [ k ] (Expr.mk_ite ~loc cond set at_k) )
      in
      let clear = Stmt.mk_assert_expr ~loc ~spec_error:lent_already was_clear in
      let write = Stmt.mk_field_write ~loc target field flipped in
      ( Stmt.mk_block_stmt ~loc ~kind:Ghost
          (if from then [ read; write ] else [ read; clear; write ]),
        [ value ] )
  | App (Read, [ target; (App (Var field, [], _) as field_expr) ], _), None ->
      let clear =
        Stmt.mk_assert_expr ~loc ~spec_error:lent_already
          (Expr.mk_app ~loc ~typ:Type.perm Own
             [ target; field_expr; Expr.mk_bool ~loc false; Expr.mk_real ~loc 1.0 ])
      in
      let write = Stmt.mk_field_write ~loc target field (Expr.mk_bool ~loc (not from)) in
      ( Stmt.mk_block_stmt ~loc ~kind:Ghost (if from then [ write ] else [ clear; write ]),
        [] )
  | _ -> Error.internal_error loc "A lent flag is not a field location"

(** The formals of [callee] that [vars] mentions, with the arguments [call] gives them. *)
let call_arg_pairs ~loc (callee : Callable.call_decl) (call : Stmt.call_desc) vars =
  let explicit, _ = Callable.explicit_implicit_formals callee in
  let implicit = Callable.implicit_arguments callee call in
  let call = Callable.normalized callee call in
  if
    List.exists implicit ~f:(fun ((formal : Type.var_decl), arg) ->
        Option.is_none arg && Set.mem vars formal.var_name)
  then
    Error.unsupported_error loc
      "A loan over an implicit parameter needs the call to give its argument"
  else
    match List.zip explicit call.call_args with
    | Unequal_lengths -> Error.internal_error loc "A call's arguments do not match"
    | Ok pairs ->
        pairs
        @ List.filter_map implicit ~f:(fun (formal, arg) ->
            Option.map arg ~f:(fun arg -> (formal, arg)))

(** The returns of [callee] that [vars] mentions, with the variables [call] assigns. *)
let call_return_pairs ~loc (callee : Callable.call_decl) (call : Stmt.call_desc) vars =
  let mentioned (r : Type.var_decl) = Set.mem vars r.var_name in
  (* The call assigns a prefix of the returns: those after it are omitted implicit ones. *)
  let assigned, omitted =
    List.split_n callee.call_decl_returns (List.length call.call_lhs)
  in
  if List.exists omitted ~f:mentioned then
    Error.unsupported_error loc "A loan over a return needs the call to assign it"
  else if not (List.exists assigned ~f:mentioned) then []
  else
    List.map (List.zip_exn assigned call.call_lhs) ~f:(fun ((r : Type.var_decl), lhs) ->
        (r, Expr.mk_var ~typ:r.var_type lhs))

(** The formals of [callee] in [e] replaced by the arguments of [call], and with
    [~returns] its returns by the variables [call] assigns them to. *)
let subst_call_args ?(returns = false) ~loc (callee : Callable.call_decl)
    (call : Stmt.call_desc) e =
  let vars = Expr.local_vars e in
  let pairs = call_arg_pairs ~loc callee call vars in
  let pairs =
    if returns then pairs @ call_return_pairs ~loc callee call vars else pairs
  in
  Expr.alpha_renaming e
    (List.fold pairs
       ~init:(Map.empty (module QualIdent))
       ~f:(fun map ((formal : Type.var_decl), arg) ->
         Map.set map ~key:(QualIdent.from_ident formal.var_name) ~data:arg))

(** The variables of the arguments that [r] depends on, of their values before [call]. *)
let loan_arg_vars ~loc callee call (r : loan_ref) =
  let exprs =
    (r.instance :: Option.to_list r.key) @ Option.to_list (Option.map r.over ~f:snd)
  in
  let vars = Set.union_list (module Ident) (List.map exprs ~f:Expr.local_vars) in
  call_arg_pairs ~loc callee call vars
  |> List.filter_map ~f:(fun ((formal : Type.var_decl), arg) ->
      Option.some_if (Set.mem vars formal.var_name) (Expr.local_vars arg))
  |> Set.union_list (module Ident)

(** [call] of [callee] with its omitted implicit arguments bound where a loan of [callee]
    depends on one, and the ghost bind that gives their values. *)
let complete_loan_args ~loc (callee : Callable.call_decl) (call : Stmt.call_desc) :
    (Stmt.t list * Stmt.call_desc) Rewriter.t =
  let open Rewriter.Syntax in
  let loan_vars (r : loan_ref) =
    (r.instance :: Option.to_list r.key) @ Option.to_list (Option.map r.over ~f:snd)
    |> List.map ~f:Expr.local_vars
    |> Set.union_list (module Ident)
  in
  let vars =
    Set.union_list (module Ident) (List.map (lends callee @ repays callee) ~f:loan_vars)
  in
  let omitted = Callable.omitted_formals callee call in
  if
    not
      (List.exists omitted ~f:(fun (formal : Type.var_decl) ->
           Set.mem vars formal.var_name))
  then Rewriter.return ([], call)
  else
    let+ bind, call = AtomicityAnalysis.bind_omitted_args ~loc callee call omitted in
    ([ bind ], call)

(** A physical step: the check before it, and whether the condition's families are dirty
    after it. *)
let step ctx state ~loc ~touched : (Stmt.t list * state) Rewriter.t =
  let open Rewriter.Syntax in
  let touched = dirties state touched in
  if state.dirty && state.region = 0 then
    let+ check, state = point ctx state ~loc point_msg in
    ([ check ], { state with dirty = touched })
  else Rewriter.return ([], { state with dirty = state.dirty || touched })

(** The checks of a call to a procedure: before it, the frame with the callee's crash
    condition; for a logically atomic callee also after it, when the frame holds the
    atomic postcondition. Afterwards the condition holds again. A spawned thread's crash
    condition is [true]: what it takes is lost at a crash. The callee covers the loans it
    takes and those it returns; the frame, the caller's others. *)
let rewrite_call ctx state ~loc (call : Stmt.call_desc) (callee : Callable.call_decl) :
    (Stmt.t list * Stmt.t list * state) Rewriter.t =
  let open Rewriter.Syntax in
  let callee_loan ~returns e =
    make_loan ~loc (map_loan_ref e ~f:(subst_call_args ~returns ~loc callee call))
  in
  let* takes = Rewriter.List.map (repays callee) ~f:(callee_loan ~returns:false) in
  let given = lends callee in
  let* gives =
    match given with
    | _ :: _ when call.call_is_spawn ->
        Error.type_error loc "A spawned call cannot return a loan"
    | es -> Rewriter.List.map es ~f:(callee_loan ~returns:true)
  in
  let loan_call = not (List.is_empty takes && List.is_empty gives) in
  (* The loans the callee returns are of the arguments' values before the call, and of the
     values it returns. *)
  let lhs =
    List.filter_map call.call_lhs ~f:(fun qi ->
        Option.some_if (not (QualIdent.is_qualified qi)) (QualIdent.unqualify qi))
    |> Set.of_list (module Ident)
  in
  let* () =
    match
      List.find_map given ~f:(fun r ->
          Set.choose (Set.inter lhs (loan_arg_vars ~loc callee call r)))
    with
    | Some var ->
        Error.unsupported_error loc
          (Printf.sprintf
             !"A call that returns a loan cannot assign %{Ident#user}, which the loan \
               depends on"
             var)
    | None -> Rewriter.return ()
  in
  let* taken, state =
    Rewriter.List.fold_left takes ~init:([], state) ~f:(fun (stmts, state) l ->
        let+ more, state = take ~loc ~assigned:ctx.assigned state l in
        (stmts @ more, state))
  in
  (* The callee's loans join the caller's once it returns. *)
  let finish ~before ~after state =
    let+ given, state =
      Rewriter.List.fold_left gives ~init:([], state) ~f:(fun (stmts, state) l ->
          let+ stmt, state = give ~loc ~assigned:ctx.assigned state l in
          (stmts @ [ stmt ], state))
    in
    (taken @ before, after @ given, state)
  in
  (* As written: its inline predicates are expanded with the lemma it goes into, where its
     formals are in scope. *)
  let callee_condition =
    if call.call_is_spawn then []
    else
      List.map (crash_specs callee) ~f:(fun spec ->
          { spec with Stmt.spec_atomic = false; spec_error = [] })
  in
  let* spec_fams =
    specs_families
      (if call.call_is_spawn then callee.call_decl_precond
       else callee.call_decl_precond @ callee.call_decl_postcond)
  in
  let families = held state in
  let relevant =
    (not (List.is_empty callee_condition))
    || touches ctx spec_fams || loan_call
    || not (List.is_empty families)
  in
  if Callable.is_physical_atomic callee then
    if loan_call then
      Error.unsupported_error loc "A physically atomic procedure cannot lend or repay"
    else
      let* before, state = step ctx state ~loc ~touched:(touches ctx spec_fams) in
      finish ~before ~after:[] state
  else if state.region > 0 then
    if relevant then unsupported_region_call loc else finish ~before:[] ~after:[] state
  else if not relevant then
    let* before, state = step ctx state ~loc ~touched:false in
    finish ~before ~after:[] state
  else if trivial ctx families then
    let* () =
      match state.proof with
      | Some proof -> unconsumed_proof proof
      | None -> Rewriter.return ()
    in
    finish ~before:[] ~after:[] { state with dirty = false }
  else if
    (not call.call_is_spawn) && (not loan_call)
    && same_condition ctx callee call
    && List.is_empty families
  then Rewriter.return ([], [], { state with dirty = false })
  else
    let ensures = callee_condition in
    let* pre_lemma =
      check_lemma ~loc ~callee ~formals:callee.call_decl_formals
        ~requires:(non_atomic callee.call_decl_precond)
        ~ensures
    in
    let proof = proof_at ctx ~loc state.proof in
    let* before =
      frame_check ctx ~families ~loc pre_lemma call ~args:call.call_args
        ~implicit:call.call_implicit_args ~proof call_msg
    in
    let state =
      {
        state with
        dirty = false;
        proof = None;
        default_used = state.default_used || is_default proof;
      }
    in
    if (not (is_atomic_spec callee)) || call.call_is_spawn then
      finish ~before:[ before ] ~after:[] state
    else if List.length call.call_lhs <> List.length callee.call_decl_returns then
      Error.unsupported_error loc
        "A crash check after this call needs all of its results assigned"
    else
      let returns =
        List.map callee.call_decl_returns ~f:(fun (ret : Type.var_decl) ->
            { ret with var_implicit = false })
      in
      let* post_lemma =
        check_lemma ~loc ~callee
          ~formals:(callee.call_decl_formals @ returns)
          ~requires:(non_atomic callee.call_decl_postcond)
          ~ensures
      in
      let* lhs =
        Rewriter.List.map call.call_lhs ~f:(fun qi ->
            let* symbol = Rewriter.find qi in
            let+ var_decl = Rewriter.Symbol.reify_var_decl symbol in
            Expr.from_var_decl var_decl)
      in
      let proof = proof_at ctx ~loc state.committed_proof in
      let* after =
        frame_check ctx ~families ~loc post_lemma call ~args:(call.call_args @ lhs)
          ~implicit:call.call_implicit_args ~proof call_committed_msg
      in
      finish ~before:[ before ] ~after:[ after ]
        {
          state with
          committed_proof = None;
          default_used = state.default_used || is_default proof;
        }

(** Whether [stmt] contains a physical step: a crash point inside an open region is its
    opening. *)
let rec contains_step (stmt : Stmt.t) : bool Rewriter.t =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Block { block_kind = Atomic; _ } -> Rewriter.return true
  | Block { block_body; _ } -> Rewriter.List.exists block_body ~f:contains_step
  | Cond { cond_then; cond_else; _ } ->
      let* t = contains_step cond_then in
      if t then Rewriter.return true else contains_step cond_else
  | Loop _ -> Rewriter.return true
  | StmtExt (CrashWith _) -> Rewriter.return false
  | StmtExt _ -> Rewriter.return true
  | Basic (Call { call_name; _ }) -> (
      let+ callee = find_callable call_name in
      match callee with
      | Some { call_decl = { call_decl_kind = Proc; _ }; _ } -> true
      | _ -> false)
  | Basic (FieldWrite { field_write_field; _ }) -> (
      let+ field = Rewriter.resolve_and_find_opt ~read_only:true field_write_field in
      match field with
      | Some (_, symbol) -> (
          match Rewriter.Symbol.orig_symbol symbol with
          | Module.FieldDef { field_is_ghost; _ } -> not field_is_ghost
          | _ -> true)
      | None -> true)
  | Basic (New _) | Basic (BasicStmtExt _) -> Rewriter.return true
  | Basic _ -> Rewriter.return false

(** Opens (+1) or closes (-1) an invariant or atomic update. *)
let region_change (stmt : Stmt.t) : int Rewriter.t =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Basic (AUAction { auaction_kind = OpenAU _ }) -> Rewriter.return 1
  | Basic (AUAction { auaction_kind = CommitAU _ | AbortAU _ }) -> Rewriter.return (-1)
  | Basic (Use { use_kind; use_name; _ }) -> (
      let+ callee = find_callable use_name in
      match callee with
      | Some { call_decl = { call_decl_kind = Invariant; _ }; _ } -> (
          match use_kind with Unfold -> 1 | Fold -> -1)
      | _ -> 0)
  | _ -> Rewriter.return 0

let is_ghost_field qi =
  let open Rewriter.Syntax in
  let+ field = Rewriter.resolve_and_find_opt ~read_only:true qi in
  match field with
  | Some (_, symbol) -> (
      match Rewriter.Symbol.orig_symbol symbol with
      | Module.FieldDef { field_is_ghost; _ } -> field_is_ghost
      | _ -> false)
  | None -> false

(** Whether a ghost step may change the chunks of the condition's families. *)
let ghost_step_touches ctx (stmt : Stmt.t) : bool Rewriter.t =
  let open Rewriter.Syntax in
  let names qi = Set.singleton (module QualIdent) qi in
  match stmt.stmt_desc with
  | Basic (Spec (Exhale, spec)) ->
      let+ fams = families spec.spec_form in
      touches ctx fams
  | Basic (Fpu { fpu_field; _ }) ->
      let+ fams =
        families (Expr.mk_app ~loc:stmt.stmt_loc ~typ:Type.bool (Var fpu_field) [])
      in
      touches ctx (Set.union fams (names fpu_field))
  | Basic (FieldWrite { field_write_field; _ }) ->
      Rewriter.return (touches ctx (names field_write_field))
  | Basic (Use { use_name; _ }) -> (
      let* callee = find_callable use_name in
      match callee with
      | Some { call_def = FuncDef { func_body = Some body }; _ } ->
          let+ fams = families body in
          touches ctx (Set.add fams use_name)
      | _ -> Rewriter.return true)
  | Basic (Call { call_name; _ }) -> (
      let* callee = find_callable call_name in
      match callee with
      | Some { call_decl; _ } ->
          let+ fams = specs_families call_decl.call_decl_precond in
          touches ctx fams
      | None -> Rewriter.return true)
  | Basic (AUAction { auaction_kind = CommitAU _ | AbortAU _ }) -> Rewriter.return true
  | Basic (BasicStmtExt _) | StmtExt _ -> Rewriter.return true
  | _ -> Rewriter.return false

let physical_step ctx state (stmt : Stmt.t) ~touched =
  let open Rewriter.Syntax in
  let loc = stmt.stmt_loc in
  let+ before, state = step ctx state ~loc ~touched in
  match before with
  | [] -> (stmt, state)
  | before -> (Stmt.mk_block_stmt ~loc (before @ [ stmt ]), state)

(** The first [crash with] in [stmt]. *)
let rec find_crash_with (stmt : Stmt.t) : Stmt.t option =
  match stmt.stmt_desc with
  | StmtExt (CrashWith proof) -> Some proof
  | Block { block_body; _ } -> List.find_map block_body ~f:find_crash_with
  | Cond { cond_then; cond_else; _ } ->
      Option.first_some (find_crash_with cond_then) (find_crash_with cond_else)
  | Loop { loop_prebody; loop_postbody; _ } ->
      Option.first_some (find_crash_with loop_prebody) (find_crash_with loop_postbody)
  | _ -> None

(** The first [crash from] in [stmt] outside crash proofs. *)
let rec find_crash_from (stmt : Stmt.t) : location option =
  match stmt.stmt_desc with
  | StmtExt (CrashFrom _) -> Some stmt.stmt_loc
  | Block { block_body; _ } -> List.find_map block_body ~f:find_crash_from
  | Cond { cond_then; cond_else; _ } ->
      Option.first_some (find_crash_from cond_then) (find_crash_from cond_else)
  | Loop { loop_prebody; loop_postbody; _ } ->
      Option.first_some (find_crash_from loop_prebody) (find_crash_from loop_postbody)
  | _ -> None

let modified_vars (stmt : Stmt.t) : IdentSet.t Rewriter.t =
  let open Rewriter.Syntax in
  let+ ext_hooks = Rewriter.current_ext_hooks in
  Stmt.make_stmt_local_vars_modified
    ~basic_stmt_ext_local_vars_modified:ext_hooks.basic_stmt_ext_local_vars_modified
    ~stmt_ext_local_vars_modified:ext_hooks.stmt_ext_local_vars_modified stmt
  |> Set.of_list (module Ident)

(** The context of crash conditions [specs], with [stmt] the code they hold throughout,
    which must not assign their variables. *)
let make_context ~(scope : string) ~decl ~default_proof (specs : Stmt.spec list)
    (stmt : Stmt.t) : context Rewriter.t =
  let open Rewriter.Syntax in
  let spec = List.hd_exn specs in
  let source_condition =
    Expr.mk_and (List.map specs ~f:(fun spec -> spec.Stmt.spec_form))
  in
  let* condition =
    Elaboration.rewrite_inline_preds_expr (Set.empty (module QualIdent)) source_condition
  in
  let* condition_families = families condition in
  let* modified = modified_vars stmt in
  match Set.choose (Set.inter modified (Expr.local_vars source_condition)) with
  | Some var ->
      Error.type_error (Expr.to_loc spec.spec_form)
        (Printf.sprintf
           !"The crash condition mentions %{Ident#user}, which the %s assigns"
           var scope)
  | None ->
      Rewriter.return
        {
          condition;
          source_condition;
          condition_loc = Expr.to_loc spec.spec_form;
          condition_families;
          decl;
          default_proof;
          assigned = Set.empty (module Ident);
        }

(** A loop's crash condition: its own, whose frame check is at its entry, or the enclosing
    one. *)
let loop_context ctx state ~loc (loop : Stmt.loop_desc) :
    (context * Stmt.t list * bool) Rewriter.t =
  let open Rewriter.Syntax in
  match
    List.filter_map loop.loop_contract_ext ~f:(function
      | Crashes spec -> Some spec
      | _ -> None)
  with
  | [] -> (
      match state.proof with
      | Some proof -> unconsumed_proof proof
      | None -> Rewriter.return (ctx, [], false))
  | specs ->
      let body = Stmt.mk_block_stmt ~loc [ loop.loop_prebody; loop.loop_postbody ] in
      let* inner =
        make_context ~scope:"loop" ~decl:ctx.decl ~default_proof:None specs body
      in
      let same = Expr.alpha_equal inner.source_condition ctx.source_condition in
      (* The default proof proves the procedure's condition. *)
      let inner = { inner with assigned = ctx.assigned } in
      let inner =
        if same then { inner with default_proof = ctx.default_proof } else inner
      in
      if same && Option.is_none state.proof then Rewriter.return (inner, [], false)
      else
        let give_up =
          List.map loop.loop_contract ~f:(fun spec ->
              Stmt.mk_exhale_spec ~loc { spec with Stmt.spec_atomic = false })
        in
        let grant = Stmt.mk_inhale_expr ~loc inner.condition in
        let proof = proof_at ctx ~loc state.proof in
        let+ entry =
          discarded ctx ~families:[] ~loc ?proof (give_up @ [ grant ]) loop_msg
        in
        (inner, [ entry ], is_default proof)

(** Whether [stmt] lends, repays or calls a procedure that does. *)
let rec uses_loans (stmt : Stmt.t) : bool Rewriter.t =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | StmtExt (Lend _ | Repay _) -> Rewriter.return true
  | Block { block_body; _ } -> Rewriter.List.exists block_body ~f:uses_loans
  | Cond { cond_then; cond_else; _ } ->
      let* t = uses_loans cond_then in
      if t then Rewriter.return true else uses_loans cond_else
  | Loop { loop_prebody; loop_postbody; _ } ->
      let* t = uses_loans loop_prebody in
      if t then Rewriter.return true else uses_loans loop_postbody
  | Basic (Call { call_name; _ }) -> (
      let+ callee = find_callable call_name in
      match callee with
      | Some { call_decl; _ } ->
          not (List.is_empty (lends call_decl) && List.is_empty (repays call_decl))
      | None -> false)
  | _ -> Rewriter.return false

(** At a return, the loans outstanding must be those the procedure declares it returns. *)
let exit_loans ~loc (decl : Callable.call_decl) state : Stmt.t list Rewriter.t =
  let open Rewriter.Syntax in
  if not state.live then Rewriter.return []
  else
    let+ declared = Rewriter.List.map (lends decl) ~f:(make_loan ~loc) in
    declared_loans ~loc
      ~undeclared:
        "This loan may be outstanding on return, which the procedure does not declare \
         with lends"
      ~held:(held state) state.families declared
    |> List.map ~f:(fun (e, spec_error) -> Stmt.mk_assert_expr ~loc ~spec_error e)

(** The bounds after a conditional: those of either branch. *)
let join_bounds (s1 : state) (s2 : state) =
  Map.merge s1.bounds s2.bounds ~f:(fun ~key:_ v ->
      let b1, b2 =
        match v with
        | `Both (b1, b2) -> (b1, b2)
        | `Left b1 -> (b1, Some [])
        | `Right b2 -> (Some [], b2)
      in
      Some
        (Option.map2 b1 b2 ~f:(fun k1 k2 ->
             k1 @ List.filter k2 ~f:(fun k -> not (List.mem k1 k ~equal:Expr.alpha_equal)))))

(** The invariants of the loans that [stmt] lends, repays, or calls a procedure that does.
*)
let rec loan_invs (stmt : Stmt.t) : QualIdentSet.t Rewriter.t =
  let open Rewriter.Syntax in
  let head (r : loan_ref) =
    match r.instance with
    | App (Var qi, _, _) -> Set.singleton (module QualIdent) qi
    | _ -> Set.empty (module QualIdent)
  in
  let union stmts =
    let+ sets = Rewriter.List.map stmts ~f:loan_invs in
    Set.union_list (module QualIdent) sets
  in
  match stmt.stmt_desc with
  | StmtExt (Lend r | Repay r) -> Rewriter.return (head r)
  | Block { block_body; _ } -> union block_body
  | Cond { cond_then; cond_else; _ } -> union [ cond_then; cond_else ]
  | Loop { loop_prebody; loop_postbody; _ } -> union [ loop_prebody; loop_postbody ]
  | Basic (Call { call_name; _ }) -> (
      let+ callee = find_callable call_name in
      match callee with
      | Some { call_decl; _ } ->
          Set.union_list
            (module QualIdent)
            (List.map (lends call_decl @ repays call_decl) ~f:head)
      | None -> Set.empty (module QualIdent))
  | _ -> Rewriter.return (Set.empty (module QualIdent))

(** The bounds of the families of [invs] become unknown. *)
let forget_bounds state invs =
  List.fold state.families ~init:state.bounds ~f:(fun bounds f ->
      if Set.mem invs f.inv then Map.set bounds ~key:f.lent.var_name ~data:None
      else bounds)

let rec rewrite_stmt ctx state (stmt : Stmt.t) : (Stmt.t * state) Rewriter.t =
  let open Rewriter.Syntax in
  let loc = stmt.stmt_loc in
  match stmt.stmt_desc with
  | Block ({ block_kind = Atomic; _ } as block) ->
      let* lending = uses_loans stmt in
      if not lending then physical_step ctx state stmt ~touched:true
      else
        let* before, state = step ctx state ~loc ~touched:true in
        let+ body, inner =
          rewrite_stmts ctx { state with region = state.region + 1 } block.block_body
        in
        ( Stmt.mk_block_stmt ~loc
            (before @ [ { stmt with stmt_desc = Block { block with block_body = body } } ]),
          { inner with region = state.region; dirty = true } )
  | Block block ->
      let+ body, state = rewrite_stmts ctx state block.block_body in
      ({ stmt with stmt_desc = Block { block with block_body = body } }, state)
  | Cond cond ->
      let* cond_then, state_then = rewrite_stmt ctx state cond.cond_then in
      let* cond_else, state_else =
        rewrite_stmt ctx
          {
            state with
            guard_vars = state_then.guard_vars;
            families = state_then.families;
          }
          cond.cond_else
      in
      (* A branch consumes its own proofs; one from before stays pending unless both
         branches consume it. *)
      let branch_proof (branch : state) =
        match branch.proof with
        | Some proof when not (Option.equal phys_equal branch.proof state.proof) ->
            unconsumed_proof proof
        | proof -> Rewriter.return proof
      in
      let* proof_then = branch_proof state_then in
      let+ proof_else = branch_proof state_else in
      ( { stmt with stmt_desc = Cond { cond with cond_then; cond_else } },
        {
          dirty = state_then.dirty || state_else.dirty;
          region = Int.max state_then.region state_else.region;
          proof = Option.first_some proof_then proof_else;
          committed_proof = None;
          families = state_else.families;
          bounds = join_bounds state_then state_else;
          loop_invs = state.loop_invs;
          live = state_then.live || state_else.live;
          changed = Set.union state_then.changed state_else.changed;
          guard_vars = state_else.guard_vars;
          default_used = state_then.default_used || state_else.default_used;
        } )
  | Loop loop ->
      (* An iteration may start in any state its invariant allows. *)
      let* inner, entry, entry_default = loop_context ctx state ~loc loop in
      let* invs = loan_invs stmt in
      let loop_invs = Set.union state.loop_invs invs in
      let* loop_prebody, iteration =
        rewrite_stmt inner
          {
            initial with
            region = state.region;
            families = state.families;
            bounds = forget_bounds state invs;
            loop_invs;
            guard_vars = state.guard_vars;
          }
          loop.loop_prebody
      in
      let* loop_postbody, last = rewrite_stmt inner iteration loop.loop_postbody in
      let* () =
        match last.proof with
        | Some proof -> unconsumed_proof proof
        | None -> Rewriter.return ()
      in
      let* declared =
        Rewriter.List.map
          (List.filter_map loop.loop_contract_ext ~f:(function
            | Lends r -> Some r
            | _ -> None))
          ~f:(make_loan ~loc)
      in
      let declares (f : family) =
        List.exists declared ~f:(fun d -> QualIdent.equal d.l_inv f.inv)
      in
      let changed =
        List.filter last.families ~f:(fun f -> Set.mem last.changed f.lent.var_name)
      in
      let+ () =
        match List.find changed ~f:(fun f -> not (declares f)) with
        | Some f when List.is_empty declared ->
            Error.type_error loc
              (Printf.sprintf
                 !"This loop changes the loans of %{QualIdent#user} outstanding: declare \
                   them with lends"
                 f.inv)
        | Some f ->
            Error.type_error loc
              (Printf.sprintf
                 !"This loop changes the loans of %{QualIdent#user} outstanding, which \
                   its lends do not declare"
                 f.inv)
        | None -> Rewriter.return ()
      in
      let invariants =
        declared_loans ~loc
          ~undeclared:
            "This loan may be outstanding in this loop, which its lends do not declare"
          ~held:(List.filter last.families ~f:declares)
          (List.filter last.families ~f:declares)
          declared
        |> List.map ~f:(fun (e, spec_error) -> Stmt.mk_spec ~spec_error e)
      in
      let loop_contract_ext =
        List.filter loop.loop_contract_ext ~f:(function Lends _ -> false | _ -> true)
      in
      let stmt =
        {
          stmt with
          stmt_desc =
            Loop
              {
                loop with
                loop_prebody;
                loop_postbody;
                (* Pure, so checked before the invariants' resources. *)
                loop_contract = invariants @ loop.loop_contract;
                loop_contract_ext;
              };
        }
      in
      ( (if List.is_empty entry then stmt else Stmt.mk_block_stmt ~loc (entry @ [ stmt ])),
        {
          state with
          dirty = true;
          proof = None;
          families = last.families;
          bounds =
            forget_bounds
              {
                last with
                bounds =
                  Map.merge_skewed state.bounds last.bounds ~combine:(fun ~key:_ b _ -> b);
              }
              invs;
          changed = Set.union state.changed last.changed;
          guard_vars = last.guard_vars;
          default_used = state.default_used || entry_default || last.default_used;
        } )
  | StmtExt (CrashWith proof) -> (
      match state.proof with
      | Some _ ->
          Error.type_error proof.stmt_loc "The next crash point already has a proof"
      | None ->
          Rewriter.return
            (Stmt.mk_block_stmt ~loc [], { state with dirty = true; proof = Some proof }))
  | StmtExt (CrashFrom _) -> Error.type_error loc crash_from_msg
  | StmtExt (Lend r) ->
      let* loan = make_loan ~loc r in
      let* given, state = give ~loc ~assigned:ctx.assigned state loan in
      let+ lowered, vars = flip_flag ~loc r ~from:false in
      ( Stmt.mk_block_stmt ~loc [ lowered; given ],
        { state with dirty = true; guard_vars = vars @ state.guard_vars } )
  | StmtExt (Repay r) ->
      let* loan = make_loan ~loc r in
      let* taken, state = take ~loc ~assigned:ctx.assigned state loan in
      let+ lowered, vars = flip_flag ~loc r ~from:true in
      ( Stmt.mk_block_stmt ~loc (taken @ [ lowered ]),
        { state with dirty = true; guard_vars = vars @ state.guard_vars } )
  | StmtExt _ ->
      Error.unsupported_error loc
        "This statement is not supported yet in a procedure with a crash condition"
  | Basic (BasicStmtExt _) -> physical_step ctx state stmt ~touched:true
  | Basic (Return _) ->
      let* before, state =
        if state.dirty && state.region = 0 then
          let+ check, state = point ctx state ~loc exit_msg in
          ([ check ], state)
        else Rewriter.return ([], state)
      in
      let+ asserts = exit_loans ~loc ctx.decl state in
      ( Stmt.mk_block_stmt ~loc (before @ asserts @ [ stmt ]),
        { state with dirty = false; live = false } )
  | Basic (Call call) -> (
      let* callee = find_callable call.call_name in
      match callee with
      | Some { call_decl = { call_decl_kind = Proc; _ } as callee; _ } ->
          let* bind, call = complete_loan_args ~loc callee call in
          let stmt = { stmt with stmt_desc = Basic (Call call) } in
          let+ before, after, state = rewrite_call ctx state ~loc call callee in
          if List.is_empty bind && List.is_empty before && List.is_empty after then
            (stmt, state)
          else (Stmt.mk_block_stmt ~loc (bind @ before @ [ stmt ] @ after), state)
      | _ ->
          let+ dirty = ghost_step_touches ctx stmt in
          (stmt, { state with dirty = state.dirty || dirties state dirty }))
  | Basic (FieldWrite { field_write_field; _ }) ->
      let* ghost = is_ghost_field field_write_field in
      let* touched = ghost_step_touches ctx stmt in
      if ghost then
        Rewriter.return (stmt, { state with dirty = state.dirty || dirties state touched })
      else physical_step ctx state stmt ~touched
  | Basic (New _) -> physical_step ctx state stmt ~touched:false
  | Basic _ ->
      let+ dirty = ghost_step_touches ctx stmt in
      (stmt, { state with dirty = state.dirty || dirties state dirty })

and rewrite_stmts ctx state (stmts : Stmt.t list) : (Stmt.t list * state) Rewriter.t =
  let open Rewriter.Syntax in
  let rec go acc state = function
    | [] -> Rewriter.return (List.rev acc, state)
    | stmt :: rest ->
        let* change = region_change stmt in
        let* opening_check =
          if change > 0 && state.region = 0 && state.dirty then
            let* step = Rewriter.List.exists rest ~f:contains_step in
            if step then
              let+ check, state = point ctx state ~loc:stmt.stmt_loc point_msg in
              ([ check ], { state with dirty = false })
            else Rewriter.return ([], state)
          else Rewriter.return ([], state)
        in
        let opening_check, state = opening_check in
        (* A proof right after a call is offered to the check after its commit first. *)
        let committed_proof, rest' =
          match (stmt.stmt_desc, rest) with
          | Basic (Call _), { stmt_desc = StmtExt (CrashWith proof); _ } :: rest' ->
              (Some proof, rest')
          | _ -> (None, rest)
        in
        let* stmt, state = rewrite_stmt ctx { state with committed_proof } stmt in
        let state = { state with region = Int.max 0 (state.region + change) } in
        let rest =
          match state.committed_proof with
          | Some proof ->
              Stmt.{ stmt_desc = StmtExt (CrashWith proof); stmt_loc = proof.stmt_loc }
              :: rest'
          | None -> rest'
        in
        go
          ((stmt :: List.rev opening_check) @ acc)
          { state with committed_proof = None }
          rest
  in
  go [] state stmts

(** Whether the field [qi] is the lent flag of an invariant, which is declared in the
    field's module. *)
let is_lent_flag (qi : qual_ident) : bool Rewriter.t =
  let open Rewriter.Syntax in
  match QualIdent.path qi with
  | [] -> Rewriter.return false
  | _ ->
      let+ m = Rewriter.find_and_reify_module (QualIdent.pop qi) in
      List.exists m.mod_def ~f:(function
        | Module.SymbolDef (CallDef { call_decl; _ }) -> (
            match lent_flag call_decl with
            | Some (App (Read, [ _; App (Var field, [], _) ], _)) ->
                QualIdent.equal field qi
            | _ -> false)
        | _ -> false)

(** Only [lend] and [repay] change a lent flag, which is allocated [false], or [false] at
    every key. *)
let rec check_flag_writes (stmt : Stmt.t) : unit Rewriter.t =
  let open Rewriter.Syntax in
  let loc = stmt.stmt_loc in
  match stmt.stmt_desc with
  | Block { block_body; _ } -> Rewriter.List.iter block_body ~f:check_flag_writes
  | Cond { cond_then; cond_else; _ } ->
      let* () = check_flag_writes cond_then in
      check_flag_writes cond_else
  | Loop { loop_prebody; loop_postbody; _ } ->
      let* () = check_flag_writes loop_prebody in
      check_flag_writes loop_postbody
  | Basic (FieldWrite { field_write_field; _ }) ->
      let+ lent = is_lent_flag field_write_field in
      if lent then Error.type_error loc "A lent flag changes only by lend and repay"
  | Basic (New { new_args; _ }) ->
      Rewriter.List.iter new_args ~f:(fun (field, init) ->
          let+ lent = is_lent_flag field in
          match init with
          | Some (App (Bool false, [], _))
          | Some (Binder (Compr, _, _, App (Bool false, [], _), _)) ->
              ()
          | _ when lent -> Error.type_error loc "A lent flag is allocated false"
          | _ -> ())
  | _ -> Rewriter.return ()

(** The context of a procedure without a crash condition that uses loans. *)
let loan_context ~decl ~loc =
  let condition = Expr.mk_bool ~loc true in
  {
    condition;
    source_condition = condition;
    condition_loc = loc;
    condition_families = Set.empty (module QualIdent);
    decl;
    default_proof = default_proof decl;
    assigned = Set.empty (module Ident);
  }

(** Walks the body of a procedure, which starts with the loans it takes. *)
let rewrite_body ctx (body : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let* assigned = modified_vars body in
  let ctx = { ctx with assigned } in
  let open Rewriter.Syntax in
  let decl = ctx.decl in
  let loc = body.stmt_loc in
  let* entry_loans = Rewriter.List.map (repays decl) ~f:(make_loan ~loc) in
  let* entry, state =
    Rewriter.List.fold_left entry_loans ~init:([], initial) ~f:(fun (stmts, state) l ->
        let+ stmt, state = give ~loc ~assigned:ctx.assigned state l in
        (stmts @ [ stmt ], state))
  in
  let* body, state = rewrite_stmt ctx state body in
  let* exit, state =
    if state.dirty then
      let+ exit, state = point ctx state ~loc exit_msg in
      ([ exit ], state)
    else
      match state.proof with
      | Some proof -> unconsumed_proof proof
      | None -> Rewriter.return ([], state)
  in
  let* () =
    match ctx.default_proof with
    | Some proof when not state.default_used ->
        Error.type_error proof.stmt_loc
          "Every crash point has a proof of its own, so this default proof is unused"
    | _ -> Rewriter.return ()
  in
  let* asserts = exit_loans ~loc decl state in
  let+ decls =
    Rewriter.List.map (List.rev state.guard_vars) ~f:(fun var_decl ->
        let var_def = { Stmt.var_decl; var_init = None; var_is_free = NotFree } in
        let havoc_var = QualIdent.from_ident var_decl.var_name in
        let+ () = Rewriter.introduce_symbol (Module.VarDef var_def) in
        Stmt.
          {
            stmt_desc = Basic (Havoc { havoc_var; havoc_is_init = true });
            stmt_loc = loc;
          })
  in
  let no_loans = List.map state.families ~f:(no_loans ~loc) in
  match (decls @ no_loans @ entry, exit @ asserts) with
  | [], [] -> body
  | before, after -> Stmt.mk_block_stmt ~loc (before @ (body :: after))

(** Inserts the crash points of a procedure with a crash condition or loans. *)
let rewrite_callable (callable : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  let decl = callable.call_decl in
  let no_crash_with body msg =
    match (find_crash_with body, find_crash_from body) with
    | _ when Option.is_some (default_proof decl) ->
        Error.type_error (Option.value_exn (default_proof decl)).stmt_loc msg
    | Some proof, _ -> Error.type_error proof.stmt_loc msg
    | None, Some loc -> Error.type_error loc crash_from_msg
    | None, None -> Rewriter.return callable
  in
  let with_body body = { callable with call_def = ProcDef { proc_body = Some body } } in
  match (decl.call_decl_kind, callable.call_def) with
  | Proc, ProcDef { proc_body = Some body } ->
      let* () = check_flag_writes body in
      let* body_loans = uses_loans body in
      let loans = body_loans || not (List.is_empty (lends decl @ repays decl)) in
      begin match crash_specs decl with
      | _ :: _ when Callable.is_physical_atomic decl ->
          let* _ =
            no_crash_with body "A physically atomic procedure has no inner crash points"
          in
          if loans then
            Error.unsupported_error decl.call_decl_loc
              "A physically atomic procedure cannot lend or repay"
          else
            let+ ctx =
              make_context ~scope:"procedure" ~decl ~default_proof:None (crash_specs decl)
                body
            in
            (* One step: its crash points are its entry and exit. *)
            let loc = body.stmt_loc in
            with_body
              (Stmt.mk_block_stmt ~loc
                 [
                   check ctx ~families:[] ~loc point_msg;
                   body;
                   check ctx ~families:[] ~loc exit_msg;
                 ])
      | _ :: _ as specs ->
          let* ctx =
            make_context ~scope:"procedure" ~decl ~default_proof:(default_proof decl)
              specs body
          in
          let+ body = rewrite_body ctx body in
          with_body body
      | [] when loans ->
          let+ body = rewrite_body (loan_context ~decl ~loc:decl.call_decl_loc) body in
          with_body body
      | [] ->
          no_crash_with body
            "A crash proof needs a procedure with a crash condition or a loan"
      end
  | _, ProcDef { proc_body = Some body } ->
      let* () = check_flag_writes body in
      no_crash_with body
        "A crash proof needs a procedure with a crash condition or a loan"
  | _ -> Rewriter.return callable
