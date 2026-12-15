  $ dune exec -- raven --shh --extension crash ./loan_no_flag.rav
  [Error] File "./loan_no_flag.rav", line 15, columns 7-13:
  15 |   proc borrow(c: Ref)
              ^^^^^^
  Type Error: A loan needs an invariant whose crash part may be lent.
  [1]
