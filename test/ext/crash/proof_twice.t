  $ dune exec -- raven --shh --extension crash ./proof_twice.rav
  [Error] File "./proof_twice.rav", line 12, columns 15-18:
  12 |     crash with { }
                      ^^^
  Type Error: The next crash point already has a proof.
  [1]
