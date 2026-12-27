(** The back end: lowering, the generation of verification conditions and their checking
    with an SMT solver. *)

module ExpressionMatching = ExpressionMatching
module Lowering = Lowering
module ResourceProgram = ResourceProgram
module Smt = Smt
module SymbolicExecution = SymbolicExecution
module SymbolicLowering = SymbolicLowering
module VerificationBackend = VerificationBackend

module Checker = struct
  include Checker

  let check_module ?(check_procedure = VcgProcedure.check) =
    Checker.check_module ~check_procedure
end

module CheckerContext = CheckerContext
module Counterexample = Counterexample
module Dependencies = Dependencies
module Fingerprints = Fingerprints
module SmtPreamble = SmtPreamble
module BitVectors = BitVectors
module VerificationCache = VerificationCache
