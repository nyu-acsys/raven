  $ dune exec -- raven --shh --extension crash ./keyed_token_shape.rav
  [Error] File "./keyed_token_shape.rav", line 12, columns 12-47:
  12 |     crashes exists v: Int :: own(loc(0).blk, v) with c.toks
                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: A crash part with a keyed token must be a quantifier over one key of the token's key type.
  [1]
