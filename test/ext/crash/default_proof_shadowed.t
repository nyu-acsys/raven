  $ dune exec -- raven --shh --extension crash ./default_proof_shadowed.rav
  [Error] File "./default_proof_shadowed.rav", line 15, columns 17-20:
  15 |     crashes with { }
                        ^^^
  Type Error: Every crash point has a proof of its own, so this default proof is unused.
  [1]
