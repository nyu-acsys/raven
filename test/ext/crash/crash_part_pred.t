  $ dune exec -- raven --shh --extension crash ./crash_part_pred.rav
  [Error] File "./crash_part_pred.rav", line 9, columns 7-13:
  9 |   pred blocks(c: Ref)
             ^^^^^^
  Type Error: Only an invariant can have a crash part.
  [1]
