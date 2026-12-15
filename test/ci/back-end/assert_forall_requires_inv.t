  $ dune exec -- raven --shh ./assert_forall_requires_inv.rav
  [Error] File "./assert_forall_requires_inv.rav", line 26, columns 4-23:
  26 |     unfold cell_inv(r);
           ^^^^^^^^^^^^^^^^^^^
  Verification Error: Invariant cell_inv is not in the current mask.
  [1]
