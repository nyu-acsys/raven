  $ dune exec -- raven --shh ./limited_functions.rav
  [Error] File "./limited_functions.rav", line 25, columns 9-31:
  25 |   assert even(n) == even(n - 2);
                ^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [1]
