val of_symbols : ?predicate_keys:bool -> Ast.Module.symbol list -> int list
(** Include predicate and invariant key tuples when they are synthesized during symbolic
    execution. *)
