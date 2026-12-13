(** Names shared by heap translation and resource witness computation. *)

open Ast
open Util

let field_heap_name (field_name : qual_ident) =
  let field_name_str = QualIdent.to_string field_name in
  let field_name_str = ProgUtils.serialize field_name_str in
  Ident.make Loc.dummy (field_name_str ^ "$Heap") 0

let field_heap_name2 (field_name : qual_ident) =
  let field_name_str = QualIdent.to_string field_name in
  let field_name_str = ProgUtils.serialize field_name_str in
  Ident.make Loc.dummy (field_name_str ^ "$Heap2") 0

let pred_heap_name (pred_name : qual_ident) =
  let pred_name_str = QualIdent.to_string pred_name in
  let pred_name_str = ProgUtils.serialize pred_name_str in
  Ident.make Loc.dummy (pred_name_str ^ "$Heap") 0

let pred_heap_name2 (pred_name : qual_ident) =
  let pred_name_str = QualIdent.to_string pred_name in
  let pred_name_str = ProgUtils.serialize pred_name_str in
  Ident.make Loc.dummy (pred_name_str ^ "$Heap2") 0

let au_heap_name (callable_name : qual_ident) =
  let callable_name_str = QualIdent.to_string callable_name in
  let callable_name_str = ProgUtils.serialize callable_name_str in
  Ident.make Loc.dummy (callable_name_str ^ "$AU_Heap") 0

let au_heap_name2 (callable_name : qual_ident) =
  let callable_name_str = QualIdent.to_string callable_name in
  let callable_name_str = ProgUtils.serialize callable_name_str in
  Ident.make Loc.dummy (callable_name_str ^ "$AU_Heap2") 0

let resource_heap_name = function
  | Expr.FieldResource field -> field_heap_name field
  | Expr.PredicateResource pred -> pred_heap_name pred
  | Expr.AtomicUpdateResource call -> au_heap_name call

(** The variables that heap scalarization introduces for single heap entries. *)
let scalar_chunk_name = "$scalar$Chunk"

let is_scalar_chunk (name : Ident.t) =
  Base.String.is_prefix name.ident_name ~prefix:scalar_chunk_name

(** Whether [name] is a heap's, rather than a snapshot's or another variable's. Scalar
    chunks stand for heap entries, so cuts retire them like heaps. *)
let is_heap (name : Ident.t) =
  Base.List.exists [ "$Heap"; "$Heap2"; "$AU_Heap"; "$AU_Heap2" ] ~f:(fun suffix ->
      Base.String.is_suffix name.ident_name ~suffix)
  && not (ProgUtils.is_abort_frame name)
  || is_scalar_chunk name

(** The witness functions that choose an element of a set, whose solving needs the heap
    arrays. *)
let set_choice_name = "$choose_set_element"

let is_set_choice (name : Ident.t) =
  Base.String.is_prefix name.ident_name ~prefix:set_choice_name
