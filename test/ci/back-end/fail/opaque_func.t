  $ dune exec -- raven --shh ./opaque_func.rav
  [Error] File "./opaque_func.rav", line 6, columns 9-22:
  6 |   assert count(2) == 2;
               ^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./opaque_func.rav", line 11, columns 9-22:
  11 |   assert count(2) == 2;
                ^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./opaque_func.rav", line 19, columns 9-22:
  19 |   assert count(4) == 4;
                ^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./opaque_func.rav", line 27, columns 11-24:
  27 |     assert count(4) == 4;
                  ^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./opaque_func.rav", line 32, columns 9-22:
  32 |   assert count(3) == 3;
                ^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./opaque_func.rav", line 35, columns 17-17:
  35 | opaque func wrong(x: Int) returns (r: Int)
                        ^
  Verification Error: The postcondition of wrong may not hold.
  [Error] File "./opaque_func.rav", line 36, columns 10-15:
  36 |   ensures r > x
                 ^^^^^
  Related Location: This assertion may not hold.
  [Error] File "./opaque_func.rav", line 50, columns 9-20:
  50 |   assert inc(0) == 1;
                ^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./opaque_func.rav", line 55, columns 9-20:
  55 |   assert inc(1) == 2;
                ^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [1]
  $ dune exec -- raven --shh --backend=symbolic --shared-solver ./opaque_func.rav
  [Error] File "./opaque_func.rav", line 6, columns 9-22:
  6 |   assert count(2) == 2;
               ^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./opaque_func.rav", line 11, columns 9-22:
  11 |   assert count(2) == 2;
                ^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./opaque_func.rav", line 19, columns 9-22:
  19 |   assert count(4) == 4;
                ^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./opaque_func.rav", line 27, columns 11-24:
  27 |     assert count(4) == 4;
                  ^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./opaque_func.rav", line 32, columns 9-22:
  32 |   assert count(3) == 3;
                ^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./opaque_func.rav", line 35, columns 17-17:
  35 | opaque func wrong(x: Int) returns (r: Int)
                        ^
  Verification Error: The postcondition of wrong may not hold.
  [Error] File "./opaque_func.rav", line 50, columns 9-20:
  50 |   assert inc(0) == 1;
                ^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./opaque_func.rav", line 55, columns 9-20:
  55 |   assert inc(1) == 2;
                ^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [1]
