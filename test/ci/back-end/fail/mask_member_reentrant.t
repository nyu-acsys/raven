  $ dune exec -- raven --shh mask_member_reentrant.rav
  [Error] File "mask_member_reentrant.rav", line 48, columns 2-22:
  48 |   ApplyTouch.apply(x);
         ^^^^^^^^^^^^^^^^^^^^
  Verification Error: Missing fold for unfolded invariant cell(x).
  [Error] File "mask_member_reentrant.rav", line 47, columns 2-17:
  47 |   unfold cell(x);
         ^^^^^^^^^^^^^^^
  Related Location: cell(x) was unfolded here.
  [1]
