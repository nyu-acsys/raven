  $ dune exec -- raven --shh --extension crash ./crash_part_token.rav
  [Error] File "./crash_part_token.rav", line 10, columns 36-41:
  10 |     crashes own(loc(0).blk, 0) with c.tok
                                           ^^^^^
  Type Error: A crash part's token must be a location of a ghost field that is not a resource algebra, or of type Library.DisjSet[K].
  [1]
