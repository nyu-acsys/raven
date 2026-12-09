(** The verification backends: how a compilation unit is lowered, and how the lowered
    units are checked. *)

open Base
open Ast

(** The backend a run uses, with its options. *)
type choice = Vcg | Symbolic of { branch_timeout : int; joins : bool }

let default_branch_timeout = 5

module type S = sig
  type lowered
  (** A lowered compilation unit, which only this backend checks. *)

  val lower :
    ext_hooks:Rewriter.ext_hooks ->
    diagnostics:Util.Diagnostics.t ->
    SymbolTbl.t ->
    Module.t ->
    SymbolTbl.t * lowered

  val module_def : lowered -> Module.t
  (** The unit's lowered form, as logged. *)

  val predicate_keys : bool
  (** Whether predicate instances are keyed by tuples of their arguments, which need their
      tuple sorts declared. *)

  val cache_key : string list
  (** What tells this backend's verification results apart in a cache. *)

  val check :
    SymbolTbl.t -> CheckerContext.context -> lowered list -> CheckerContext.context
  (** Checks the units together: the library and the program share one symbol table. *)
end

type 'lowered t = (module S with type lowered = 'lowered)
type lowered_unit = { module_def : Module.t; lemma_calls : CallGraph.Graph.t }

let lemma_call_graph units =
  List.fold units ~init:CallGraph.Graph.empty ~f:(fun graph unit ->
      CallGraph.Graph.union graph unit.lemma_calls)

(** Verification condition generation; [scalarize] lets lowering replace heap arrays by
    their chunks. *)
let vcg ~scalarize : (module S) =
  (module struct
    type lowered = lowered_unit

    let lower ~ext_hooks ~diagnostics tbl md =
      let tbl, module_def, lemma_calls =
        Lowering.lower_module ~tbl ~ext_hooks ~diagnostics ~scalarize md
      in
      (tbl, { module_def; lemma_calls })

    let module_def (unit : lowered) = unit.module_def
    let predicate_keys = false
    let cache_key = []

    let check tbl context units =
      Checker.check_module ~check_procedure:VcgProcedure.check
        (List.map units ~f:module_def)
        (lemma_call_graph units) tbl context
  end)

(** Symbolic execution of the procedures' resource transfers. *)
let symbolic ~branch_timeout ~joins : (module S) =
  (module struct
    type lowered = lowered_unit

    let lower ~ext_hooks ~diagnostics tbl md =
      let tbl, module_def, lemma_calls =
        SymbolicLowering.lower_module ~tbl ~ext_hooks ~diagnostics md
      in
      (tbl, { module_def; lemma_calls })

    let module_def (unit : lowered) = unit.module_def
    let predicate_keys = true
    let cache_key = if joins then [ "symbolic"; "joins" ] else [ "symbolic" ]

    let check tbl context units =
      Checker.check_module
        ~extra_dependencies:(SymbolicLowering.dependencies tbl)
        ~check_procedure:(SymbolicExecution.check ~branch_timeout ~join_paths:joins tbl)
        (List.map units ~f:module_def)
        (lemma_call_graph units) tbl context
  end)

(** The backend [choice] selects; counterexamples need the heap arrays kept. *)
let of_choice ~counterexamples = function
  | Vcg -> vcg ~scalarize:(not counterexamples)
  | Symbolic { branch_timeout; joins } -> symbolic ~branch_timeout ~joins
