  $ dune exec -- raven --shh --extension crash ./crash_inv_fail.rav
  [Error] File "./crash_inv_fail.rav", line 22, columns 12-19:
  22 |     crashes block() with c.tok
                   ^^^^^^^
  Verification Error: The invariant may not entail its crash part.
  [Error] File "./crash_inv_fail.rav", line 11, columns 21-39:
  11 |     exists v: Int :: own(loc(0).blk, v)
                            ^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "./crash_inv_fail.rav", line 31, columns 17-39:
  31 |     crash with { crash from log_inv(c); }
                        ^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: An invariant here, or the token of its crash part, may not be held.
  [Error] File "./crash_inv_fail.rav", line 31, columns 28-38:
  31 |     crash with { crash from log_inv(c); }
                                   ^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "./crash_inv_fail.rav", line 38, columns 40-62:
  38 |     crash with { crash from log_inv(c); crash from log_inv(c); }
                                               ^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: An invariant here, or the token of its crash part, may not be held.
  [Error] File "./crash_inv_fail.rav", line 38, columns 51-61:
  38 |     crash with { crash from log_inv(c); crash from log_inv(c); }
                                                          ^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "./crash_inv_fail.rav", line 47, columns 17-39:
  47 |     crash with { crash from log_inv(c); }
                        ^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: Cannot call log_inv$crash_from$no_mask. The invariant log_inv required by log_inv$crash_from$no_mask is not available in the current mask.
  [Error] File "./crash_inv_fail.rav", line 56, columns 12-49:
  56 |     crashes (exists v: Int :: own(loc(1).blk, v)) with c.tok
                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: The invariant may not entail its crash part.
  [Error] File "./crash_inv_fail.rav", line 56, columns 30-48:
  56 |     crashes (exists v: Int :: own(loc(1).blk, v)) with c.tok
                                     ^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
