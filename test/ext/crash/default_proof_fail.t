  $ dune exec -- raven --shh --extension crash ./default_proof_fail.rav
  [Error] File "./default_proof_fail.rav", line 17, column 2 to line 21, column 3:
  17 |   {
         ^
  Verification Error: Failed to fold predicate. The body of the predicate may not hold at this point.
  [Error] File "./default_proof_fail.rav", line 9, columns 29-47:
  9 |     exists v: Int, w: Int :: own(loc(0).blk, v) && own(loc(1).blk, w)
                                   ^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "./default_proof_fail.rav", line 28, columns 26-44:
  28 |     crashes with { assert own(loc(1).blk, x); }
                                 ^^^^^^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./default_proof_fail.rav", line 29, column 2 to line 33, column 3:
  29 |   {
         ^
  Related Location: The default crash proof runs at this crash point.
  [Error] File "./default_proof_fail.rav", line 28, columns 26-44:
  28 |     crashes with { assert own(loc(1).blk, x); }
                                 ^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
