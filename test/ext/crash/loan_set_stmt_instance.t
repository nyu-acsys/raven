  $ dune exec -- raven --shh --extension crash ./loan_set_stmt_instance.rav
  [Error] File "./loan_set_stmt_instance.rav", line 24, columns 4-67:
  24 |     lend forall a: Int :: 0 <= a && a < 2 ==> blocks_inv(ms[a])[a];
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Unsupported Error: A lend or repay statement over keys needs one invariant instance for all keys.
  [1]
