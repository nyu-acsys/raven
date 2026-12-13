Deterministic witnesses take precedence over arbitrary set-member choices.
Conditional and dependent witnesses retain their guards and resource facts.

  $ dune exec -- raven --shh ./witness_choice_priority.rav
  Verification successful.

An unconditional witness read from a field is bound directly.

  $ dune exec -- raven --shh --verbosity=debug --only=determined_field ./witness_choice_priority.rav > /dev/null 2>&1
  $ grep -Fq 'Witness binding' log.smt2
  $ grep -F '(declare-fun $skolem_' log.smt2
  [1]
