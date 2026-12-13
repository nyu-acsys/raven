  $ dune exec -- raven --shh ./au_in_loop_pending.rav
  [Error] File "./au_in_loop_pending.rav", line 16, columns 14-46:
  16 |     invariant !go ==> auCommit<incr>(t, x, ())
                     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: This loop invariant may not be maintained.
  [Error] File "./au_in_loop_pending.rav", line 16, columns 22-46:
  16 |     invariant !go ==> auCommit<incr>(t, x, ())
                             ^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This atomic update predicate may not hold.
  [1]
