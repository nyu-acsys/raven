  $ dune exec -- raven --shh ./stale_close.rav
  [Error] File "./stale_close.rav", line 11, columns 2-21:
  11 |   unfold child(z, 0);
         ^^^^^^^^^^^^^^^^^^^
  Verification Error: Cannot unfold child: the available mask entry's arguments are not provably equal to this instance's.
  [1]
