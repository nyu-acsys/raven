  $ dune exec -- raven --shh ./witness_stale.rav
  [Error] File "./witness_stale.rav", line 10, columns 2-17:
  10 |   unfold root(z);
         ^^^^^^^^^^^^^^^
  Verification Error: Cannot unfold root: the available mask entry's arguments are not provably equal to this instance's.
  [1]
