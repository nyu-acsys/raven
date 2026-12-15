  $ dune exec -- raven --shh --extension crash ./proof_no_condition.rav
  [Error] File "./proof_no_condition.rav", line 10, columns 15-18:
  10 |     crash with { }
                      ^^^
  Type Error: A crash proof needs a procedure with a crash condition or a loan.
  [1]
