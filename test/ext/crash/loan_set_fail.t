  $ dune exec -- raven --shh --extension crash ./loan_set_fail.rav
  [Error] File "./loan_set_fail.rav", line 72, column 2 to line 78, column 3:
  72 |   {
         ^
  Verification Error: A loan declared with lends may not be outstanding here.
  [1]
