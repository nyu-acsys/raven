  $ dune exec -- raven --shh mask_member_family.rav
  [Error] File "mask_member_family.rav", line 61, columns 2-22:
  61 |   ApplyLocal.apply(x);
         ^^^^^^^^^^^^^^^^^^^^
  Verification Error: Cannot call apply. The invariant cell required by apply is not available in the current mask.
  [1]
