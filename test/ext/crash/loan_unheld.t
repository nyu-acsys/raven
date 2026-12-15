  $ dune exec -- raven --shh --extension crash ./loan_unheld.rav
  [Error] File "./loan_unheld.rav", line 29, columns 4-22:
  29 |     repay lock_inv(l);
           ^^^^^^^^^^^^^^^^^^
  Type Error: No loan of Lock.lock_inv is outstanding here.
  [1]
