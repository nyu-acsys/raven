  $ dune exec -- raven --shh ./inline_fold_warning.rav
  [Warning] File "./inline_fold_warning.rav", line 12, columns 2-14:
  12 |   unfold p(x);
         ^^^^^^^^^^^^
  Folding or unfolding the inline predicate p has no effect: its body stands for it
  [Warning] File "./inline_fold_warning.rav", line 13, columns 2-12:
  13 |   fold p(x);
         ^^^^^^^^^^
  Folding or unfolding the inline predicate p has no effect: its body stands for it
  Verification successful.
