  $ dune exec -- raven --shh --extension crash ./loan_spawn.rav
  [Error] File "./loan_spawn.rav", line 42, columns 4-21:
  42 |     spawn acquire(l);
           ^^^^^^^^^^^^^^^^^
  Type Error: A spawned call cannot return a loan.
  [1]
