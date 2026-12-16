  $ dune exec -- raven --shh --extension crash ./loan_assign_fail.rav
  [Error] File "./loan_assign_fail.rav", line 73, columns 4-20:
  73 |     a := next(m, a);
           ^^^^^^^^^^^^^^^^
  Unsupported Error: A call that returns a loan cannot assign a, which the loan depends on.
  [1]
