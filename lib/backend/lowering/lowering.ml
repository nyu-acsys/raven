(** The VCG lowering entry point used by the driver. *)

open Ast

(** Lower an elaborated compilation unit and return its VCG form and lemma call graph. All
    compilation units are elaborated before any is lowered because resource preparation
    changes the types of fields shared across units. *)
let lower_module ?(tbl = SymbolTbl.create ()) ?ext_hooks ?diagnostics
    ?(counterexamples = false) (m : Module.t) =
  assert (SymbolTbl.curr_is_root tbl);
  let open Rewriter.Syntax in
  let lower =
    let* program = ResourceProgram.prepare m in
    let+ m = VcgLowering.lower ~counterexamples program in
    (m, ResourceProgram.lemma_calls program)
  in
  let tbl, (m, lemma_calls) = Rewriter.eval ?ext_hooks ?diagnostics lower tbl in
  (tbl, m, lemma_calls)
