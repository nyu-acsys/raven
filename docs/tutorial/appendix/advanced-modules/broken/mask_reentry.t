  $ dune exec -- raven --shh ./mask_reentry.rav
  [Error] File "./mask_reentry.rav", line 49, columns 2-21:
  49 |   ApplyTouch.apply(x)
         ^^^^^^^^^^^^^^^^^^^
  Verification Error: Missing fold for unfolded invariant cell(x).
  [Error] File "./mask_reentry.rav", line 48, columns 2-16:
  48 |   unfold cell(x)
         ^^^^^^^^^^^^^^
  Related Location: cell(x) was unfolded here.
  [1]
