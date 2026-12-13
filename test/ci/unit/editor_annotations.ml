(* The editor text of inherited clauses. *)

open Base
open Raven
open Ast

let position cnum =
  { Util.Loc.pos_fname = "f"; pos_lnum = 1; pos_bol = 0; pos_cnum = cnum }

let loc start stop = Util.Loc.make (position start) (position stop)
let ident ?(at = Util.Loc.dummy) name = Ident.make at name 0
let decl name = Type.mk_var_decl ~loc:Util.Loc.dummy (ident name) Type.int
let use ~at name = Expr.mk_var ~typ:Type.int (QualIdent.from_ident (ident ~at name))
let content = "x > 0 && x < 9"

let text exprs =
  Frontend.Typing.EditorAnnotations.renamed_clause_text ~content ~span_start:0 ~span_end:5
    ~renaming:[ (decl "x", decl "y") ]
    exprs

(* An occurrence in the clause is renamed. *)
let () = assert (String.equal (text [ use ~at:(loc 0 1) "x" ]) "y > 0")

(* An occurrence outside the clause's text keeps the text, with the renaming named. *)
let () = assert (String.equal (text [ use ~at:(loc 9 10) "x" ]) "x > 0  // where x is y")

(* An inherited opens clause whose span is shorter than its keyword, as in a program built
   through the API, is not annotated. *)
let () =
  let file = Stdlib.Filename.temp_file "inherited" ".rav" in
  Stdio.Out_channel.write_all file ~data:content;
  let at start stop =
    Util.Loc.make
      { (position start) with pos_fname = file }
      { (position stop) with pos_fname = file }
  in
  let decl =
    Callable.mk_call_decl ~kind:Proc ~name:(ident "call") ~loc:(at 0 2)
      ~bound:{ bound_kind = Opens; bound_entries = []; bound_loc = at 0 2 }
      ()
  in
  let diagnostics = Util.Diagnostics.create () in
  Frontend.Typing.EditorAnnotations.record_inherited_contract ~diagnostics
    ~member:(ident "call")
    ~source:(QualIdent.from_ident (ident "I"))
    ~source_loc:(at 0 2) ~renaming:[] decl;
  Stdlib.Sys.remove file
