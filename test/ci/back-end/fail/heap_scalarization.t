  $ dune exec -- raven --shh heap_scalarization.rav
  [Error] File "heap_scalarization.rav", line 12, columns 9-15:
  12 |   assert x != y;
                ^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "heap_scalarization.rav", line 20, columns 9-15:
  20 |   assert x != y;
                ^^^^^^
  Verification Error: This assertion may be violated.
  [1]
