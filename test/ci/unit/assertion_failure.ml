(* A failed check of a spec without errors is still reported. *)

open Base
open Raven
open Backend
open Ast

let () =
  let loc = Util.Loc.dummy in
  let callable = QualIdent.from_ident (Ident.make loc "p" 0) in
  let spec = Stmt.mk_spec (Expr.mk_bool false) in
  List.iter [ Smt.SmtSolver.Invalid; Inconclusive; Timeout ] ~f:(fun result ->
      let diagnostics = CheckerContext.assertion_failure ~result spec callable loc in
      assert (not (List.is_empty diagnostics)))
