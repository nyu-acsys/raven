  $ dune exec -- raven --shh --extension crash ./crash_from_assertion_fail.rav
  [Error] File "./crash_from_assertion_fail.rav", line 27, columns 17-85:
  27 |     crash with { crash from forall b: Int :: 0 <= b && b < 2 ==> block_inv(cs[b], b); }
                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: An invariant here, or the token of its crash part, may not be held.
  [Error] File "./crash_from_assertion_fail.rav", line 27, columns 65-84:
  27 |     crash with { crash from forall b: Int :: 0 <= b && b < 2 ==> block_inv(cs[b], b); }
                                                                        ^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "./crash_from_assertion_fail.rav", line 35, columns 17-76:
  35 |     crash with { crash from forall b: Int :: b == 0 ==> block_inv(cs[b], b); }
                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: Cannot call block_inv$crash_from$no_mask. The invariant block_inv required by block_inv$crash_from$no_mask is not available in the current mask.
  [1]
