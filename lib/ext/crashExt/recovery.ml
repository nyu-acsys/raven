(** Recovery procedures: recovery may itself crash, so its crash condition must entail its
    precondition (idempotence), and that precondition must survive a crash. *)

open Base
open Ast

let is_recovery (decl : Callable.call_decl) =
  List.exists decl.call_decl_modifiers ~f:(function
    | CrashPoints.Recovery -> true
    | _ -> false)

(** A lemma whose proof obligation is that the crash condition of [decl] entails its
    precondition, for some values of its implicit parameters: a restarted recovery may
    choose them anew, while the crash condition may mention the current ones. *)
let idempotence_lemma (decl : Callable.call_decl) : unit Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc (List.hd_exn (CrashPoints.crash_specs decl)).spec_form in
  let* condition = CrashPoints.condition decl in
  let explicit, implicit =
    List.partition_tf decl.call_decl_formals ~f:(fun formal ->
        not formal.Type.var_implicit)
  in
  let fresh =
    List.map implicit ~f:(fun (formal : Type.var_decl) ->
        {
          formal with
          var_name = Ident.fresh loc formal.var_name.ident_name;
          var_implicit = false;
        })
  in
  let renaming =
    List.fold2_exn implicit fresh
      ~init:(Map.empty (module QualIdent))
      ~f:(fun map (formal : Type.var_decl) fresh ->
        Map.set map
          ~key:(QualIdent.from_ident formal.var_name)
          ~data:(Expr.from_var_decl fresh))
  in
  let precondition =
    Expr.mk_and (List.map decl.call_decl_precond ~f:(fun s -> s.spec_form))
  in
  let goal =
    Expr.mk_binder ~loc ~typ:(Expr.to_type precondition) Exists fresh
      (Expr.alpha_renaming precondition renaming)
  in
  let formals =
    explicit
    @ List.map implicit ~f:(fun formal -> { formal with Type.var_implicit = false })
  in
  let error =
    [
      Stmt.mk_const_spec_error
        ( CrashPoints.error_kind,
          loc,
          "Recovery may not restart after a crash during recovery: its crash condition \
           may not entail its precondition" );
    ]
  in
  let name = Ident.fresh loc (decl.call_decl_name.ident_name ^ "$idempotence") in
  let lemma =
    Callable.mk_call_decl ~kind:Lemma ~name ~loc ~formals
      ~precond:[ Stmt.mk_spec (Option.value_exn condition) ]
      ~postcond:[ Stmt.mk_spec ~spec_error:error goal ]
      ()
  in
  let+ (_ : qual_ident) =
    Rewriter.introduce_typecheck_symbol' ~loc
      (Module.CallDef
         {
           call_decl = lemma;
           call_def = ProcDef { proc_body = Some (Stmt.mk_block_stmt ~loc []) };
         })
  in
  ()

let check_callable (callable : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  let decl = callable.call_decl in
  if not (is_recovery decl) then Rewriter.return callable
  else
    let* () = Rewriter.List.iter decl.call_decl_precond ~f:Durability.check_condition in
    let+ () = idempotence_lemma decl in
    callable
