  $ dune exec -- raven --shh --extension crash ./loan_flag_alloc.rav
  [Error] File "./loan_flag_alloc.rav", line 27, columns 4-47:
  27 |     l := new(held: true, out: true, tok: true);
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: A lent flag is allocated false.
  [1]
