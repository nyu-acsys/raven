  $ dune exec -- raven --shh --extension crash ./keyed_token_held_fail.rav
  [Error] File "./keyed_token_held_fail.rav", line 16, columns 12-66:
  16 |     crashes forall b: Int :: {loc(b)} 0 <= b && b < 2 ==> block(b) with c.toks
                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: The invariant may not entail its crash part.
  [Error] File "./keyed_token_held_fail.rav", line 16, columns 12-66:
  16 |     crashes forall b: Int :: {loc(b)} 0 <= b && b < 2 ==> block(b) with c.toks
                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: No witness could be computed for $held, so the value of the instance held since line 16 was used.
  [Error] File "./keyed_token_held_fail.rav", line 12, columns 21-39:
  12 |     exists v: Int :: own(loc(b).blk, v)
                            ^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
