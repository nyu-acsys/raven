  $ dune exec -- raven --shh --extension crash ./crash_from_no_part.rav
  [Error] File "./crash_from_no_part.rav", line 15, columns 17-39:
  15 |     crash with { crash from log_inv(c); }
                        ^^^^^^^^^^^^^^^^^^^^^^
  Type Error: crash from needs an invariant with a crash part.
  [1]
