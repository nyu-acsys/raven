(** An elaborated program prepared for verification. The rewriter supplies the symbol
    table for both preparation and the backend that consumes the result. *)

type t

val prepare : Ast.Module.t -> t Ast.Rewriter.t
val module_def : t -> Ast.Module.t
val lemma_calls : t -> Ast.CallGraph.Graph.t
val has_cut : Ast.Stmt.t -> bool
