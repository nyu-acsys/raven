  $ dune exec -- raven --shh ./assert_failing_conjunct.rav
  [Error] File "./assert_failing_conjunct.rav", line 10, columns 9-23:
  10 |   assert x > 0 && x < 5;
                ^^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./assert_failing_conjunct.rav", line 10, columns 18-23:
  10 |   assert x > 0 && x < 5;
                         ^^^^^
  Related Location: This assertion may not hold.
  [Error] File "./assert_failing_conjunct.rav", line 16, columns 9-19:
  16 |   assert bounded(x);
                ^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./assert_failing_conjunct.rav", line 4, columns 11-16:
  4 |   x > 0 && x < 5
                 ^^^^^
  Related Location: This assertion may not hold.
  [1]
