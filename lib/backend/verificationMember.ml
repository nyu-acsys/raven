(** Source-facing status information for procedures and named assertions. *)

open Base
open Ast
open Util

(** The status record of the assertion [name] of [spec], at [stmt]: where its error is
    reported, which is the source of an invariant too, whose statement is a call. *)
let assertion_result spec name curr_callable (stmt : Stmt.t) :
    Diagnostics.MemberStatus.procedure =
  let loc =
    match Stmt.spec_error_msg spec curr_callable (Stmt.to_loc stmt) with
    | (_, loc, _) :: _ -> loc
    | [] -> Stmt.to_loc stmt
  in
  { proc_loc = loc; proc_name = name; proc_kind = "assertion" }

(** The status record of the procedure or lemma [fully_qual_name] declared by [call_decl].
*)
let procedure fully_qual_name (call_decl : Ast.Callable.call_decl) :
    Diagnostics.MemberStatus.procedure =
  {
    proc_loc = call_decl.call_decl_loc;
    proc_name = Stdlib.Format.asprintf "%a" QualIdent.pr fully_qual_name;
    proc_kind = (match call_decl.call_decl_kind with Lemma -> "lemma" | _ -> "proc");
  }

(** The named assertions of [stmt], with their statements. *)
let rec named_assertions (stmt : Stmt.t) : (Stmt.spec * string * Stmt.t) list =
  match stmt.stmt_desc with
  | Block block -> List.concat_map block.block_body ~f:named_assertions
  | Cond cond -> named_assertions cond.cond_then @ named_assertions cond.cond_else
  | Basic (Spec (Assert, ({ spec_name = Some name; _ } as spec))) ->
      [ (spec, name, stmt) ]
  | Basic _ | Loop _ | StmtExt _ -> []
