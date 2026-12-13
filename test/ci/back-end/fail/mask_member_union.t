  $ dune exec -- raven --shh mask_member_union.rav
  [Error] File "mask_member_union.rav", line 85, columns 2-20:
  85 |   UseTwoImpl.run(x);
         ^^^^^^^^^^^^^^^^^^
  Verification Error: Cannot call run. The invariant other required by run is not available in the current mask.
  [1]
