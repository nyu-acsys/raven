  $ dune exec -- raven --shh --extension crash ./loan_lends_fail.rav
  [Error] File "./loan_lends_fail.rav", line 71, column 2 to line 81, column 3:
  71 |   {
         ^
  Verification Error: This loan may be outstanding in this loop, which its lends do not declare.
  [Error] File "./loan_lends_fail.rav", line 76, columns 29-34:
  76 |       lends forall k: Int :: i < k && k < hi ==> map_inv(m)[k]
                                    ^^^^^
  Related Location: This assertion may not hold.
  [Error] File "./loan_lends_fail.rav", line 78, columns 6-28:
  78 |       LockMap.release(m, i);
             ^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: This loan may not be outstanding here.
  [1]
