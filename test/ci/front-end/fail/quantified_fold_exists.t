  $ dune exec -- raven --shh --max-errors=0 ./quantified_fold_exists.rav
  [Error] File "./quantified_fold_exists.rav", line 8, columns 9-15:
  8 |   unfold exists x: Ref :: x in s ==> ex(x);
               ^^^^^^
  Syntax Error: Only a universal quantifier is allowed in a fold or unfold.
  [1]
