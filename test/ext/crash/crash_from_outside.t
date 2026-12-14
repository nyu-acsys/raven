  $ dune exec -- raven --shh --extension crash ./crash_from_outside.rav
  [Error] File "./crash_from_outside.rav", line 19, columns 4-26:
  19 |     crash from log_inv(c);
           ^^^^^^^^^^^^^^^^^^^^^^
  Type Error: crash from is allowed only in a crash proof.
  [1]
