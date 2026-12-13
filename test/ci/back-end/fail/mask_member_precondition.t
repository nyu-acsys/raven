  $ dune exec -- raven --shh mask_member_precondition.rav
  [Error] File "mask_member_precondition.rav", line 52, columns 2-24:
  52 |   WorkerForward.apply(x)
         ^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: Missing fold for unfolded invariant cell(z).
  [Error] File "mask_member_precondition.rav", line 51, columns 2-16:
  51 |   unfold cell(z)
         ^^^^^^^^^^^^^^
  Related Location: cell(z) was unfolded here.
  [1]
