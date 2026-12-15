  $ dune exec -- raven --shh --extension crash ./loan_kept.rav
  [Error] File "./loan_kept.rav", line 43, columns 4-15:
  43 |     acquire(l);
           ^^^^^^^^^^^
  Type Error: This loan of Lock.lock_inv is outstanding when keep returns, which does not declare it with lends.
  [1]
