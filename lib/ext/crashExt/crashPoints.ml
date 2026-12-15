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

(** [crash with { proof }]: ghost code that runs at the next crash point, before its
    check. *)
type Stmt.stmt_ext += CrashWith of Stmt.t

(** An invariant's crash part, [crashes part with token]: the durable part of its body,
    which the holder of the exclusive [token], a ghost field location, has at a crash. *)
type Stmt.contract_ext += CrashPart of { part : Stmt.spec; token : expr }

(** [crash from inv(args)]: in a crash proof, trades the token of the invariant's crash
    part for the part. *)
type Stmt.stmt_ext += CrashFrom of expr

let crash_part (decl : Callable.call_decl) : (Stmt.spec * expr) option =
  List.find_map decl.call_decl_contract_ext ~f:(function
    | CrashPart { part; token } -> Some (part, token)
    | _ -> None)

let crash_from_msg = "crash from is allowed only in a crash proof"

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

(** The resource families an assertion depends on: its fields, predicates and invariants,
    and those of the bodies of its predicates, which a proof may fold or unfold. *)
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
            | Module.CallDef { call_decl = { call_decl_kind = Pred | Invariant; _ }; _ }
              ->
                Rewriter.return (Set.add fams name)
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
  callable : ident;
}
(** The procedure being checked: its crash condition and the families it names. *)

type state = {
  dirty : bool;
      (** Whether a family of the condition may have changed since the check. *)
  region : int;  (** Open invariants and atomic updates: no crash is observed inside. *)
  proof : Stmt.t option;  (** The proof of [crash with] for the next crash point. *)
  committed_proof : Stmt.t option;
      (** The proof of a [crash with] right after a call, for the check after a logically
          atomic callee commits. *)
}

let initial = { dirty = true; region = 0; proof = None; committed_proof = None }
let touches ctx fams = not (Set.is_empty (Set.inter fams ctx.condition_families))

let check_errors ctx ~loc msg =
  [
    Stmt.mk_const_spec_error (error_kind, loc, msg);
    Stmt.mk_const_spec_error
      (Error.RelatedLoc, ctx.condition_loc, "This crash condition may not hold");
  ]

let check ctx ~loc msg =
  Stmt.mk_assert_expr ~loc ~spec_error:(check_errors ctx ~loc msg) ctx.condition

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

(** The full ownership of [token], a field location. *)
let token_assertion ~loc (token : expr) : expr =
  let value =
    Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$token") (Expr.to_type token)
  in
  Expr.mk_binder ~loc ~typ:Type.perm Exists [ value ]
    (Expr.mk_app ~loc ~typ:Type.perm Own [ token; Expr.from_var_decl value ])

(** A lemma that opens the invariant [inv], gives up the token of its crash part and
    grants the part. As an opening, its calls are checked against the mask: the code, or a
    caller, cannot have the invariant open. *)
let crash_from_lemma ~loc (inv : qual_ident) (decl : Callable.call_decl) :
    qual_ident Rewriter.t =
  let part, token = Option.value_exn (crash_part decl) in
  let formals =
    List.map decl.call_decl_formals ~f:(fun formal ->
        { formal with Type.var_implicit = false })
  in
  let args = List.map formals ~f:Expr.from_var_decl in
  let error msg = [ Stmt.mk_const_spec_error (error_kind, loc, msg) ] in
  let requires =
    [
      Stmt.mk_spec
        ~spec_error:(error "The token of this invariant's crash part may not be held")
        (token_assertion ~loc token);
      Stmt.mk_spec
        ~spec_error:(error "This invariant may not hold")
        (Expr.mk_app ~loc ~typ:Type.perm (Var inv) args);
    ]
  in
  let bound =
    Callable.
      {
        bound_kind = Opens;
        bound_entries = [ (MaskHead.Invariant inv, args) ];
        bound_loc = loc;
      }
  in
  let name = Ident.fresh_member loc (decl.call_decl_name.ident_name ^ "$crash_from") in
  let lemma =
    Callable.mk_call_decl ~kind:Lemma ~name ~loc ~formals ~precond:requires
      ~postcond:[ { part with spec_atomic = false } ]
      ~status:UserFree ~bound ()
  in
  Rewriter.introduce_typecheck_symbol' ~loc
    (Module.CallDef { call_decl = lemma; call_def = ProcDef { proc_body = None } })

(** Replaces each [crash from] in a crash proof by a call of its lemma. *)
let rec lower_crash_from (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let loc = stmt.stmt_loc in
  match stmt.stmt_desc with
  | StmtExt (CrashFrom (App (Var qi, args, _))) -> (
      let* callee = find_callable qi in
      match callee with
      | Some { call_decl = decl; _ } when Option.is_some (crash_part decl) ->
          let+ lemma = crash_from_lemma ~loc qi decl in
          Stmt.mk_call ~loc lemma args ~is_spawn:false
      | _ -> Error.internal_error loc "crash from names no invariant with a crash part")
  | StmtExt (CrashFrom _) ->
      Error.internal_error loc "crash from names no invariant with a crash part"
  | Block block ->
      let+ block_body = Rewriter.List.map block.block_body ~f:lower_crash_from in
      { stmt with stmt_desc = Block { block with block_body } }
  | Cond cond ->
      let+ cond_then = lower_crash_from cond.cond_then
      and+ cond_else = lower_crash_from cond.cond_else in
      { stmt with stmt_desc = Cond { cond with cond_then; cond_else } }
  | _ -> Rewriter.return stmt

(** Checks the caller's crash condition in a branch that runs [stmts] and then ends. *)
let discarded ctx ~loc (stmts : Stmt.t list) msg : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  (* A proof's assertions get their errors here: the pass that gives them to the body's
     does not reach into a [crash with]. *)
  let* stmts =
    Rewriter.List.map stmts ~f:(fun stmt ->
        let* stmt = lower_crash_from stmt in
        Elaboration.rewrite_stmt_error_msg ctx.callable stmt)
  in
  let nondet = Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$crash") Type.bool in
  let+ () =
    Rewriter.introduce_symbol
      (Module.VarDef { var_decl = nondet; var_init = None; var_is_free = NotFree })
  in
  Stmt.mk_block_stmt ~loc ~kind:Ghost
    [
      Stmt.mk_havoc ~loc ~is_init:true (QualIdent.from_ident nondet.var_name);
      Stmt.mk_cond ~loc
        (Some (Expr.from_var_decl nondet))
        (Stmt.mk_block_stmt ~loc
           (stmts
           @ [ check ctx ~loc msg; Stmt.mk_assume_expr ~loc (Expr.mk_bool ~loc false) ]))
        (Stmt.mk_block_stmt ~loc []);
    ]

(** [F ∗ C' ⊢ C]: the frame of a call together with the callee's crash condition entails
    the caller's, checked in a branch that runs [lemma], which gives up the callee's
    precondition and grants its crash condition. *)
let frame_check ctx ~loc (lemma : qual_ident) (call : Stmt.call_desc) ~args ~implicit
    ~proof msg : Stmt.t Rewriter.t =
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
  discarded ctx ~loc (call_stmt :: Option.to_list proof) msg

(** A crash point: the check, after the pending proof if there is one. *)
let point ctx state ~loc msg : (Stmt.t * state) Rewriter.t =
  let open Rewriter.Syntax in
  match state.proof with
  | None -> Rewriter.return (check ctx ~loc msg, state)
  | Some proof ->
      let+ stmt = discarded ctx ~loc [ proof ] msg in
      (stmt, { state with proof = None })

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

(** A physical step: the check before it, and whether the condition's families are dirty
    after it. *)
let step ctx state ~loc ~touched : (Stmt.t list * state) Rewriter.t =
  let open Rewriter.Syntax in
  if state.dirty && state.region = 0 then
    let+ check, state = point ctx state ~loc point_msg in
    ([ check ], { state with dirty = touched })
  else Rewriter.return ([], { state with dirty = state.dirty || touched })

(** The checks of a call to a procedure: before it, the frame with the callee's crash
    condition; for a logically atomic callee also after it, when the frame holds the
    atomic postcondition. Afterwards the condition holds again. A spawned thread's crash
    condition is [true]: what it takes is lost at a crash. *)
let rewrite_call ctx state ~loc (call : Stmt.call_desc) (callee : Callable.call_decl) :
    (Stmt.t list * Stmt.t list * state) Rewriter.t =
  let open Rewriter.Syntax in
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
  let relevant = (not (List.is_empty callee_condition)) || touches ctx spec_fams in
  if Callable.is_physical_atomic callee then
    let+ before, state = step ctx state ~loc ~touched:(touches ctx spec_fams) in
    (before, [], state)
  else if state.region > 0 then
    if relevant then unsupported_region_call loc else Rewriter.return ([], [], state)
  else if not relevant then
    let+ before, state = step ctx state ~loc ~touched:false in
    (before, [], state)
  else if (not call.call_is_spawn) && same_condition ctx callee call then
    Rewriter.return ([], [], { state with dirty = false })
  else
    let ensures = callee_condition in
    let* pre_lemma =
      check_lemma ~loc ~callee ~formals:callee.call_decl_formals
        ~requires:(non_atomic callee.call_decl_precond)
        ~ensures
    in
    let* before =
      frame_check ctx ~loc pre_lemma call ~args:call.call_args
        ~implicit:call.call_implicit_args ~proof:state.proof call_msg
    in
    let state = { state with dirty = false; proof = None } in
    if (not (is_atomic_spec callee)) || call.call_is_spawn then
      Rewriter.return ([ before ], [], state)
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
      let* after =
        frame_check ctx ~loc post_lemma call ~args:(call.call_args @ lhs)
          ~implicit:call.call_implicit_args ~proof:state.committed_proof
          call_committed_msg
      in
      Rewriter.return ([ before ], [ after ], { state with committed_proof = None })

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
let make_context ~(scope : string) ~callable (specs : Stmt.spec list) (stmt : Stmt.t) :
    context Rewriter.t =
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
          callable;
        }

(** A loop's crash condition: its own, whose frame check is at its entry, or the enclosing
    one. *)
let loop_context ctx state ~loc (loop : Stmt.loop_desc) :
    (context * Stmt.t list) Rewriter.t =
  let open Rewriter.Syntax in
  match
    List.filter_map loop.loop_contract_ext ~f:(function
      | Crashes spec -> Some spec
      | _ -> None)
  with
  | [] -> (
      match state.proof with
      | Some proof -> unconsumed_proof proof
      | None -> Rewriter.return (ctx, []))
  | specs ->
      let body = Stmt.mk_block_stmt ~loc [ loop.loop_prebody; loop.loop_postbody ] in
      let* inner = make_context ~scope:"loop" ~callable:ctx.callable specs body in
      if
        Expr.alpha_equal inner.source_condition ctx.source_condition
        && Option.is_none state.proof
      then Rewriter.return (inner, [])
      else
        let give_up =
          List.map loop.loop_contract ~f:(fun spec ->
              Stmt.mk_exhale_spec ~loc { spec with Stmt.spec_atomic = false })
        in
        let grant = Stmt.mk_inhale_expr ~loc inner.condition in
        let+ entry =
          discarded ctx ~loc (give_up @ (grant :: Option.to_list state.proof)) loop_msg
        in
        (inner, [ entry ])

let rec rewrite_stmt ctx state (stmt : Stmt.t) : (Stmt.t * state) Rewriter.t =
  let open Rewriter.Syntax in
  let loc = stmt.stmt_loc in
  match stmt.stmt_desc with
  | Block { block_kind = Atomic; _ } -> physical_step ctx state stmt ~touched:true
  | Block block ->
      let+ body, state = rewrite_stmts ctx state block.block_body in
      ({ stmt with stmt_desc = Block { block with block_body = body } }, state)
  | Cond cond ->
      let* cond_then, state_then = rewrite_stmt ctx state cond.cond_then in
      let* cond_else, state_else = rewrite_stmt ctx state cond.cond_else in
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
        } )
  | Loop loop ->
      (* An iteration may start in any state its invariant allows. *)
      let* inner, entry = loop_context ctx state ~loc loop in
      let* loop_prebody, iteration =
        rewrite_stmt inner { initial with region = state.region } loop.loop_prebody
      in
      let* loop_postbody, last = rewrite_stmt inner iteration loop.loop_postbody in
      let+ () =
        match last.proof with
        | Some proof -> unconsumed_proof proof
        | None -> Rewriter.return ()
      in
      let stmt =
        { stmt with stmt_desc = Loop { loop with loop_prebody; loop_postbody } }
      in
      ( (if List.is_empty entry then stmt else Stmt.mk_block_stmt ~loc (entry @ [ stmt ])),
        { state with dirty = true; proof = None } )
  | StmtExt (CrashWith proof) -> (
      match state.proof with
      | Some _ ->
          Error.type_error proof.stmt_loc "The next crash point already has a proof"
      | None ->
          Rewriter.return
            (Stmt.mk_block_stmt ~loc [], { state with dirty = true; proof = Some proof }))
  | StmtExt (CrashFrom _) -> Error.type_error loc crash_from_msg
  | StmtExt _ ->
      Error.unsupported_error loc
        "This statement is not supported yet in a procedure with a crash condition"
  | Basic (BasicStmtExt _) -> physical_step ctx state stmt ~touched:true
  | Basic (Return _) ->
      let+ before, state =
        if state.dirty && state.region = 0 then
          let+ check, state = point ctx state ~loc exit_msg in
          ([ check ], state)
        else Rewriter.return ([], state)
      in
      (Stmt.mk_block_stmt ~loc (before @ [ stmt ]), { state with dirty = false })
  | Basic (Call call) -> (
      let* callee = find_callable call.call_name in
      match callee with
      | Some { call_decl = { call_decl_kind = Proc; _ } as callee; _ } ->
          let+ before, after, state = rewrite_call ctx state ~loc call callee in
          if List.is_empty before && List.is_empty after then (stmt, state)
          else (Stmt.mk_block_stmt ~loc (before @ [ stmt ] @ after), state)
      | _ ->
          let+ dirty = ghost_step_touches ctx stmt in
          (stmt, { state with dirty = state.dirty || dirty }))
  | Basic (FieldWrite { field_write_field; _ }) ->
      let* ghost = is_ghost_field field_write_field in
      let* touched = ghost_step_touches ctx stmt in
      if ghost then Rewriter.return (stmt, { state with dirty = state.dirty || touched })
      else physical_step ctx state stmt ~touched
  | Basic (New _) -> physical_step ctx state stmt ~touched:false
  | Basic _ ->
      let+ dirty = ghost_step_touches ctx stmt in
      (stmt, { state with dirty = state.dirty || dirty })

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

(** Inserts the crash points of a procedure with a crash condition. *)
let rewrite_callable (callable : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  let decl = callable.call_decl in
  let no_crash_with body msg =
    match (find_crash_with body, find_crash_from body) with
    | Some proof, _ -> Error.type_error proof.stmt_loc msg
    | None, Some loc -> Error.type_error loc crash_from_msg
    | None, None -> Rewriter.return callable
  in
  match (decl.call_decl_kind, crash_specs decl, callable.call_def) with
  | Proc, _ :: _, ProcDef { proc_body = Some body } when Callable.is_physical_atomic decl
    ->
      let* _ =
        no_crash_with body "A physically atomic procedure has no inner crash points"
      in
      let+ ctx =
        make_context ~scope:"procedure" ~callable:decl.call_decl_name (crash_specs decl)
          body
      in
      (* One step: its crash points are its entry and exit. *)
      let loc = body.stmt_loc in
      let body =
        Stmt.mk_block_stmt ~loc
          [ check ctx ~loc point_msg; body; check ctx ~loc exit_msg ]
      in
      { callable with call_def = ProcDef { proc_body = Some body } }
  | Proc, (_ :: _ as specs), ProcDef { proc_body = Some body } ->
      let* ctx =
        make_context ~scope:"procedure" ~callable:decl.call_decl_name specs body
      in
      let loc = body.stmt_loc in
      let* body, state = rewrite_stmt ctx initial body in
      let+ body =
        if state.dirty then
          let+ exit, _ = point ctx state ~loc exit_msg in
          Stmt.mk_block_stmt ~loc [ body; exit ]
        else
          match state.proof with
          | Some proof -> unconsumed_proof proof
          | None -> Rewriter.return body
      in
      { callable with call_def = ProcDef { proc_body = Some body } }
  | _, _, ProcDef { proc_body = Some body } ->
      no_crash_with body "A crash proof needs a procedure with a crash condition"
  | _ -> Rewriter.return callable
