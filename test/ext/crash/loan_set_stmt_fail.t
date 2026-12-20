  $ dune exec -- raven --shh --extension crash ./loan_set_stmt_fail.rav
  [Error] File "./loan_set_stmt_fail.rav", line 36, columns 4-54:
  36 |     lend forall a: Int :: a == 0 ==> blocks_inv(m)[a];
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: The crash part of this invariant may be lent already.
  [Error] File "./loan_set_stmt_fail.rav", line 48, columns 4-65:
  48 |     repay forall a: Int :: a == 0 || a == 1 ==> blocks_inv(m)[a];
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: This loan may not be outstanding here.
  [Error] File "./loan_set_stmt_fail.rav", line 70, columns 4-22:
  70 |     write_set({0}, 0);
           ^^^^^^^^^^^^^^^^^^
  Verification Error: A crash here may violate the crash condition.
  [Error] File "./loan_set_stmt_fail.rav", line 68, columns 4-17:
  68 |     lend_both(m);
           ^^^^^^^^^^^^^
  Related Location: The crash part of this loan may not hold.
  [Error] File "./loan_set_stmt_fail.rav", line 12, columns 21-39:
  12 |     exists v: Int :: own(loc(a).blk, v)
                            ^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
