(** Crash invariants: an invariant's crash part must be durable and follow from its body.
*)

open Base
open Ast
open Util

(** A lemma whose proof obligation is that the body of the invariant [decl] entails its
    crash part. *)
let part_lemma (decl : Callable.call_decl) (part : Stmt.spec) (body : expr) :
    unit Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc part.spec_form in
  let expand = Elaboration.rewrite_inline_preds_expr (Set.empty (module QualIdent)) in
  let* body = expand body in
  let* spec_form = expand part.spec_form in
  let formals =
    List.map decl.call_decl_formals ~f:(fun formal ->
        { formal with Type.var_implicit = false })
  in
  let error =
    [
      Stmt.mk_const_spec_error
        (CrashPoints.error_kind, loc, "The invariant may not entail its crash part");
    ]
  in
  let name = Ident.fresh loc (decl.call_decl_name.ident_name ^ "$crash_part") in
  let lemma =
    Callable.mk_call_decl ~kind:Lemma ~name ~loc ~formals
      ~precond:[ Stmt.mk_spec body ]
      ~postcond:[ { part with spec_form; spec_atomic = false; spec_error = error } ]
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
  match (CrashPoints.crash_part decl, callable.call_def) with
  | None, _ -> Rewriter.return callable
  | Some (part, _), FuncDef { func_body = Some body } ->
      let* () = Durability.check_condition part in
      let+ () = part_lemma decl part body in
      callable
  | Some (part, _), _ ->
      Error.unsupported_error (Expr.to_loc part.spec_form)
        "A crash part of an invariant without a body is not supported yet"
