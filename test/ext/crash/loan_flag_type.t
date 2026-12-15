  $ dune exec -- raven --shh --extension crash ./loan_flag_type.rav
  [Error] File "./loan_flag_type.rav", line 11, columns 47-52:
  11 |     crashes own(loc(0).blk, 0) with c.tok lent c.out
                                                      ^^^^^
  Type Error: A crash part's lent flag must be a location of a ghost field of type Bool or Map[K, Bool] of the invariant's module.
  [1]
