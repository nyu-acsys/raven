open Base
open Raven
open Ast
open Util

let loc = Loc.dummy
let name = Ident.make loc "test" 0
let qualified = QualIdent.from_ident name

let dependencies body =
  let call_decl = Callable.mk_call_decl ~kind:Proc ~name ~loc () in
  let symbol =
    Module.CallDef { call_decl; call_def = ProcDef { proc_body = Some body } }
  in
  Backend.SymbolicLowering.dependencies (SymbolTbl.create ()) qualified symbol

let check_residual kind body =
  match dependencies body with
  | exception Error.Msg [ (Internal, _, message) ] ->
      assert (String.equal message ("Unlowered " ^ kind ^ " reached symbolic execution"))
  | _ -> failwith ("Expected an internal error for an unlowered " ^ kind)

let () =
  check_residual "call" (Stmt.mk_call ~loc qualified [] ~is_spawn:false);
  check_residual "return" (Stmt.mk_return ~loc (Expr.mk_tuple ~loc []));
  let empty = Stmt.mk_skip ~loc in
  check_residual "loop"
    {
      stmt_loc = loc;
      stmt_desc =
        Loop
          {
            loop_contract = [];
            loop_contract_ext = [];
            loop_test = Expr.mk_bool true;
            loop_prebody = empty;
            loop_postbody = empty;
          };
    }
