  $ dune exec -- raven --shh --max-errors=0 ./quantified_fold.rav
  [Error] File "./quantified_fold.rav", line 16, columns 2-46:
  16 |   fold forall x: Ref :: x in s ==> q(x, m[x]);
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: Failed to fold predicate. The body of the predicate may not hold at this point.
  [Error] File "./quantified_fold.rav", line 6, columns 17-23:
  6 |   own(x.f, v) && 0 <= v
                       ^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "./quantified_fold.rav", line 22, columns 2-45:
  22 |   unfold forall x: Ref :: x in t ==> q(x, 0);
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: Failed to unfold predicate. The predicate may not hold at this point.
  [Error] File "./quantified_fold.rav", line 22, columns 2-45:
  22 |   unfold forall x: Ref :: x in t ==> q(x, 0);
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This predicate may not hold.
  [Error] File "./quantified_fold.rav", line 28, columns 2-45:
  28 |   unfold forall i: Int :: i in s ==> half(x);
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: Could not prove the injectivity of the index expression for this iterated separating conjunction.
  [Error] File "./quantified_fold.rav", line 35, columns 9-16:
  35 |   assert q(y, 0);
                ^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./quantified_fold.rav", line 35, columns 9-16:
  35 |   assert q(y, 0);
                ^^^^^^^
  Related Location: This predicate may not hold.
  [Error] File "./quantified_fold.rav", line 43, columns 9-14:
  43 |   assert false;
                ^^^^^
  Verification Error: This assertion may be violated.
  [1]
