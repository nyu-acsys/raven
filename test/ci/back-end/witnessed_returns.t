  $ dune exec -- raven --shh ./witnessed_returns.rav
  [Error] File "./witnessed_returns.rav", line 50, columns 2-11:
  50 |   return 5;
         ^^^^^^^^^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./witnessed_returns.rav", line 48, columns 10-21:
  48 |   ensures cell(x, v1)
                 ^^^^^^^^^^^
  Related Location: This predicate may not hold.
  [Error] File "./witnessed_returns.rav", line 59, columns 1-1:
  59 | }
        ^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./witnessed_returns.rav", line 56, columns 10-21:
  56 |   ensures cell(x, v1) && v1 == v + 2
                 ^^^^^^^^^^^
  Related Location: This predicate may not hold.
  [1]

  $ dune exec -- raven --shh --backend=symbolic ./witnessed_returns.rav
  [Error] File "./witnessed_returns.rav", line 50, columns 2-11:
  50 |   return 5;
         ^^^^^^^^^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./witnessed_returns.rav", line 48, columns 10-21:
  48 |   ensures cell(x, v1)
                 ^^^^^^^^^^^
  Related Location: This resource may not be available.
  [Error] File "./witnessed_returns.rav", line 59, columns 1-1:
  59 | }
        ^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./witnessed_returns.rav", line 56, columns 10-21:
  56 |   ensures cell(x, v1) && v1 == v + 2
                 ^^^^^^^^^^^
  Related Location: This resource may not be available.
  [1]
