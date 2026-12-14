  $ dune exec -- raven --shh --extension crash ./proof_dangling.rav
  [Error] File "./proof_dangling.rav", line 12, columns 17-20:
  12 |       crash with { }
                        ^^^
  Type Error: No crash point follows this proof.
  [1]
