  $ dune exec -- raven --shh mask_member_sealed.rav
  [Error] File "mask_member_sealed.rav", line 37, columns 2-18:
  37 |   SealedT.call(x);
         ^^^^^^^^^^^^^^^^
  Verification Error: Cannot call call. The mask footprint required by call is not available in the current mask.
  [1]
