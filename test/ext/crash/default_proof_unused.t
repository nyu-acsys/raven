  $ dune exec -- raven --shh --extension crash ./default_proof_unused.rav
  [Error] File "./default_proof_unused.rav", line 8, columns 17-33:
  8 |     crashes with { assert true; }
                       ^^^^^^^^^^^^^^^^
  Type Error: A crash proof needs a procedure with a crash condition or a loan.
  [1]
