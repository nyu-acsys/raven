  $ dune exec -- raven --shh --max-errors=0 ./quantified_fold_witness.rav
  [Error] File "./quantified_fold_witness.rav", line 8, columns 24-37:
  8 |   fold forall x: Ref :: ex(x)[v := 1];
                              ^^^^^^^^^^^^^
  Syntax Error: Expected 'p(...)' or 'guard ==> p(...)' for a predicate p; witnesses in brackets need a guard, which may be 'true'.
  [1]
