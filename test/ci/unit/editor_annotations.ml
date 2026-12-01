(* An inherited clause's text is renamed only at occurrences within its span. *)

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
