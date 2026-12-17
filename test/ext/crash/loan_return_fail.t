  $ dune exec -- raven --shh --extension crash ./loan_return_fail.rav
  [Error] File "./loan_return_fail.rav", line 74, columns 4-20:
  74 |     b := pick(m, n);
           ^^^^^^^^^^^^^^^^
  Verification Error: This loan may be outstanding on return, which the procedure does not declare with lends.
  [1]
