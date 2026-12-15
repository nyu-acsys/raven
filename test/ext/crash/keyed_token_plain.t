  $ dune exec -- raven --shh --extension crash ./keyed_token_plain.rav
  [Error] File "./keyed_token_plain.rav", line 26, columns 28-41:
  26 |     crash with { crash from blocks_inv(c); }
                                   ^^^^^^^^^^^^^
  Type Error: crash from of an invariant whose crash part is keyed needs the key: I(args)[k].
  [1]
