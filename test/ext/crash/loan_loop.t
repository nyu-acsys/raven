  $ dune exec -- raven --shh --extension crash ./loan_loop.rav
  [Error] File "./loan_loop.rav", line 43, column 4 to line 48, column 5:
  43 |     while (i < n)
           ^^^^^^^^^^^^^
  Type Error: This loop changes the loans of Lock.lock_inv outstanding: declare them with lends.
  [1]
