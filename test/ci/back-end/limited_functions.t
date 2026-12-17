  $ dune exec -- raven --shh ./limited_functions.rav
  [Error] File "./limited_functions.rav", line 25, columns 9-31:
  25 |   assert even(n) == even(n - 2);
                ^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./limited_functions.rav", line 33, columns 9-26:
  33 |   assert unchecked(3) == 3;
                ^^^^^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./limited_functions.rav", line 44, columns 9-37:
  44 |   assert gap(3, lo) == 2 + gap(1, lo);
                ^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [1]
