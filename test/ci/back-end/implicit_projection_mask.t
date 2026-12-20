  $ dune exec -- raven --shh ./implicit_projection_mask.rav
  [Error] File "./implicit_projection_mask.rav", line 58, columns 4-20:
  58 |     callee_lemma(r);
           ^^^^^^^^^^^^^^^^
  Verification Error: Missing fold for unfolded invariant inv_i(r, M.x(e)), which the callee may need (the arguments identifying the two instances are not provably distinct).
  [Error] File "./implicit_projection_mask.rav", line 57, columns 4-25:
  57 |     unfold inv_i(r, e.x);
           ^^^^^^^^^^^^^^^^^^^^^
  Related Location: inv_i(r, M.x(e)) was unfolded here.
  [1]
