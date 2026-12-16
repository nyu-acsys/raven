  $ dune exec -- raven --shh --extension crash ./loan_rekey_fail.rav
  [Error] File "./loan_rekey_fail.rav", line 70, columns 4-12:
  70 |     lose(0);
           ^^^^^^^^
  Verification Error: A crash while this call runs may violate the crash condition.
  [Error] File "./loan_rekey_fail.rav", line 68, columns 4-18:
  68 |     acquire(m, a);
           ^^^^^^^^^^^^^^
  Related Location: The crash part of this loan may not hold.
  [Error] File "./loan_rekey_fail.rav", line 12, columns 21-39:
  12 |     exists v: Int :: own(loc(a).blk, v)
                            ^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
