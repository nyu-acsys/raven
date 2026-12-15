  $ dune exec -- raven --shh --extension crash ./keyed_token_fail.rav
  [Error] File "./keyed_token_fail.rav", line 26, columns 19-51:
  26 |     crashes with { crash from blocks_inv(c)[b + 1]; }
                          ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: An invariant here, or the token of its crash part, may not be held.
  [Error] File "./keyed_token_fail.rav", line 28, columns 4-25:
  28 |     unfold blocks_inv(c);
           ^^^^^^^^^^^^^^^^^^^^^
  Related Location: The default crash proof runs at this crash point.
  [Error] File "./keyed_token_fail.rav", line 26, columns 30-50:
  26 |     crashes with { crash from blocks_inv(c)[b + 1]; }
                                     ^^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "./keyed_token_fail.rav", line 27, column 2 to line 31, column 3:
  27 |   {
         ^
  Related Location: The default crash proof runs at this crash point.
  [Error] File "./keyed_token_fail.rav", line 39, columns 17-65:
  39 |     crash with { crash from blocks_inv(c)[b] && blocks_inv(c)[b]; }
                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: An invariant here, or the token of its crash part, may not be held.
  [Error] File "./keyed_token_fail.rav", line 39, columns 48-64:
  39 |     crash with { crash from blocks_inv(c)[b] && blocks_inv(c)[b]; }
                                                       ^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
