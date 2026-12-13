  $ dune exec -- raven --shh --typeonly ./omitted_explicit_argument.rav
  [Error] File "./omitted_explicit_argument.rav", line 13, columns 2-14:
  13 |   touch(_, x);
         ^^^^^^^^^^^^
  Type Error: Only an implicit argument of touch can be omitted with _.
  [1]
