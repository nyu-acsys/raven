  $ dune exec -- raven --shh --extension crash ./keyed_token_outside.rav
  [Error] File "./keyed_token_outside.rav", line 22, columns 13-29:
  22 |     requires blocks_inv(c)[0]
                    ^^^^^^^^^^^^^^^^
  Type Error: A crash part at a key, I(args)[k], is allowed only in crash from.
  [1]
