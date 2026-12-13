The symbolic backend can use a unary inverse for bounded injectivity.

  $ dune exec -- raven --shh --backend=symbolic --verbosity=debug --only=equal_indices totalized_array_injectivity.rav > output 2>&1
  $ grep -F 'Verification successful.' output
  Verification successful.
  $ grep -Fq '(declare-fun $injectivity_inverse' log.smt2

The two domains must be the same.

  $ dune exec -- raven --shh --backend=symbolic --verbosity=debug --only=asymmetric_guards totalized_array_injectivity.rav > output 2>&1
  $ grep -Fq '$injectivity_inverse' log.smt2
  [1]
