  $ dune exec -- raven --shh ./mask_predicate_budget.rav
  [Error] File "./mask_predicate_budget.rav", line 45, columns 2-21:
  45 |   ApplyTouch.apply(x)
         ^^^^^^^^^^^^^^^^^^^
  Verification Error: Missing fold for unfolded invariant log(x).
  [Error] File "./mask_predicate_budget.rav", line 44, columns 2-15:
  44 |   unfold log(x)
         ^^^^^^^^^^^^^
  Related Location: log(x) was unfolded here.
  [1]
