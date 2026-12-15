  $ dune exec -- raven --shh --extension crash ./loan_flag_write.rav
  [Error] File "./loan_flag_write.rav", line 28, columns 4-19:
  28 |     l.out := false;
           ^^^^^^^^^^^^^^^
  Type Error: A lent flag changes only by lend and repay.
  [1]
