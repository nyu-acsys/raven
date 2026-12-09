The inverse applies to tagged keys. It preserves duplicates outside the domain,
the condition guarding the assumption, and the lifetime of the fact across cuts.
The assertion itself still has to be proved.

  $ dune exec -- raven --shh --backend=symbolic totalized_array_injectivity.rav > output 2>&1
  [1]
  $ grep -Fc 'Verification Error: This assertion may be violated' output
  4
  $ grep -Fc 'solver timed out' output
  0
  [1]
