  $ dune exec -- raven --shh ./exclusive_keys.rav
  [Error] File "./exclusive_keys.rav", line 11, columns 9-14:
  11 |   assert false;
                ^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./exclusive_keys.rav", line 23, columns 9-15:
  23 |   assert a != b;
                ^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./exclusive_keys.rav", line 35, columns 9-14:
  35 |   assert false;
                ^^^^^
  Verification Error: This assertion may be violated.
  [1]
