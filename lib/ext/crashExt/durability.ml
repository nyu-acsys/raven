(** The static rules of durable state: a crash condition names only durable state, and a
    durable physical field is accessed only in physically atomic steps, on locations that
    are not allocated. *)

open Base
open Ast
open Util

let durability_error loc ~subject ~via what =
  let through =
    Option.value_map via ~default:"" ~f:(fun p ->
        Printf.sprintf " (through the predicate %s)" (QualIdent.to_string_user p))
  in
  Error.type_error loc
    (Printf.sprintf "%s must be durable, but %s%s" subject what through)

(** Checks that [e] names only durable state: durable fields, pure facts, and predicates
    declared durable or whose bodies name only durable state. [seen] holds the predicates
    already checked. *)
let rec check_expr ~subject ~via (seen : QualIdentSet.t) (e : expr) :
    QualIdentSet.t Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc e in
  match e with
  | App ((AUPred _ | AUPredCommit _), _, _) ->
      durability_error loc ~subject ~via "an atomic update does not survive a crash"
  | App (Var qi, args, _) -> (
      let* seen = check_exprs ~subject ~via seen args in
      let* resolved = Rewriter.resolve_and_find_opt ~read_only:true qi in
      match resolved with
      | None -> Rewriter.return seen
      | Some (name, symbol) -> (
          let* symbol = Rewriter.Symbol.reify symbol in
          match symbol with
          | Module.FieldDef field when not (CrashPoints.is_durable field) ->
              durability_error loc ~subject ~via
                (Printf.sprintf "the field %s is not durable"
                   (QualIdent.to_string_user name))
          | Module.CallDef { call_decl; _ } when CrashPoints.is_durable_pred call_decl ->
              Rewriter.return seen
          | Module.CallDef
              { call_decl = { call_decl_kind = Pred | Invariant; _ }; call_def }
            when not (Set.mem seen name) -> (
              let seen = Set.add seen name in
              match call_def with
              | FuncDef { func_body = Some body } ->
                  check_expr ~subject ~via:(Some name) seen body
              | _ ->
                  durability_error loc ~subject ~via
                    (Printf.sprintf "the predicate %s has no body to show that it is"
                       (QualIdent.to_string_user name)))
          | _ -> Rewriter.return seen))
  | App (_, args, _) -> check_exprs ~subject ~via seen args
  | Binder (_, _, _, body, _) -> check_expr ~subject ~via seen body

and check_exprs ~subject ~via seen es =
  Rewriter.List.fold_left es ~init:seen ~f:(fun seen e -> check_expr ~subject ~via seen e)

let check_condition (spec : Stmt.spec) : unit Rewriter.t =
  let open Rewriter.Syntax in
  let+ (_ : QualIdentSet.t) =
    check_expr ~subject:"A crash condition" ~via:None
      (Set.empty (module QualIdent))
      spec.Stmt.spec_form
  in
  ()

let durable_physical_field qi : bool Rewriter.t =
  let open Rewriter.Syntax in
  let+ resolved = Rewriter.resolve_and_find_opt ~read_only:true qi in
  match resolved with
  | Some (_, symbol) -> (
      match Rewriter.Symbol.orig_symbol symbol with
      | Module.FieldDef field -> CrashPoints.is_durable field && not field.field_is_ghost
      | _ -> false)
  | None -> false

(** Durable physical fields are accessed only in physically atomic steps: a crash leaves
    them as they were before or after such a step. *)
let rec check_accesses ~atomic (stmt : Stmt.t) : unit Rewriter.t =
  let open Rewriter.Syntax in
  let loc = stmt.stmt_loc in
  let access field =
    let* durable = durable_physical_field field in
    if durable && not atomic then
      Error.type_error loc
        (Printf.sprintf
           "The durable field %s may only be accessed in a physically atomic step"
           (QualIdent.to_string_user field))
    else Rewriter.return ()
  in
  match stmt.stmt_desc with
  | Block { block_kind; block_body } ->
      let atomic =
        atomic
        || match block_kind with Atomic -> true | Regular | Ghost | Isolated -> false
      in
      Rewriter.List.iter block_body ~f:(check_accesses ~atomic)
  | Cond { cond_then; cond_else; _ } ->
      let* () = check_accesses ~atomic cond_then in
      check_accesses ~atomic cond_else
  | Loop { loop_prebody; loop_postbody; _ } ->
      let* () = check_accesses ~atomic loop_prebody in
      check_accesses ~atomic loop_postbody
  | Basic (FieldRead { field_read_field; _ }) -> access field_read_field
  | Basic (FieldWrite { field_write_field; _ }) -> access field_write_field
  | Basic (New { new_args; _ }) ->
      Rewriter.List.iter new_args ~f:(fun (field, _) ->
          let* durable = durable_physical_field field in
          if durable then
            Error.type_error loc
              (Printf.sprintf
                 "A durable field such as %s cannot be allocated: durable locations are \
                  reached by address"
                 (QualIdent.to_string_user field))
          else Rewriter.return ())
  | Basic _ | StmtExt _ -> Rewriter.return ()

let check_callable (callable : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  let decl = callable.call_decl in
  let* () = Rewriter.List.iter (CrashPoints.crash_specs decl) ~f:check_condition in
  let+ () =
    match callable.call_def with
    | ProcDef { proc_body = Some body } ->
        check_accesses ~atomic:(Callable.is_physical_atomic decl) body
    | FuncDef { func_body = Some body } when CrashPoints.is_durable_pred decl ->
        let+ (_ : QualIdentSet.t) =
          check_expr ~subject:"The body of a durable predicate"
            ~via:(Some (QualIdent.from_ident decl.call_decl_name))
            (Set.empty (module QualIdent))
            body
        in
        ()
    | _ -> Rewriter.return ()
  in
  callable
