  $ dune exec -- raven --shh --backend=symbolic ./symbolic_exclusive_keys.rav
  [Error] File "./symbolic_exclusive_keys.rav", line 11, columns 9-14:
  11 |   assert false;
                ^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./symbolic_exclusive_keys.rav", line 29, columns 9-15:
  29 |   assert a != b;
                ^^^^^^
  Verification Error: This assertion may be violated.
  [1]
