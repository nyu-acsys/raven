  $ dune exec -- raven --shh --extension crash ./loan_keyed_part.rav
  [Error] File "./loan_keyed_part.rav", line 11, columns 12-49:
  11 |     crashes (exists v: Int :: own(loc(0).blk, v)) with m.tok lent m.out
                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: A crash part lent by key must be a quantifier over one key of the flag's key type.
  [1]
