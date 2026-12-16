  $ dune exec -- raven --shh --extension crash ./loan_kept.rav
  [Error] File "./loan_kept.rav", line 43, columns 4-15:
  43 |     acquire(l);
           ^^^^^^^^^^^
  Verification Error: This loan may be outstanding on return, which the procedure does not declare with lends.
  [1]
