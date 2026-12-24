  $ dune exec -- raven --shh --max-errors=0 ./quantified_fold.rav
  [Error] File "./quantified_fold.rav", line 20, columns 2-47:
  20 |   unfold forall x: Ref :: x in s ==> shared(x);
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: Only a predicate can be folded or unfolded under a quantifier, but shared is an invariant.
  [Error] File "./quantified_fold.rav", line 24, columns 2-45:
  24 |   unfold forall x: Ref :: x in s ==> same(x);
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: Only a predicate can be folded or unfolded under a quantifier, but same is a function.
  [Error] File "./quantified_fold.rav", line 28, columns 2-42:
  28 |   fold forall x: Ref :: x in s ==> out(x);
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: A fold or unfold under a quantifier needs all arguments of out, also the implicit ones.
  [Error] File "./quantified_fold.rav", line 32, columns 2-61:
  32 |   unfold forall x: Ref :: x in s ==> ex(x)[ghost val v := v];
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: An unfold under a quantifier cannot bind witnesses, which differ between instances; afterwards, a statement 'm :| forall ...' can bind them as a map.
  [Error] File "./quantified_fold.rav", line 36, columns 33-37:
  36 |   fold forall x: Ref, y: Ref :: {m[x]} x in s && y in s ==> ex(x)[v := m[x]];
                                        ^^^^
  Type Error: This trigger does not mention the variable y.
  [Error] File "./quantified_fold.rav", line 40, columns 24-25:
  40 |   fold forall x: Ref :: x ==> ex(x);
                               ^
  Type Error: Expected an expression of type
    Bool
  but found an expression of type
    Ref.
  [Error] File "./quantified_fold.rav", line 45, columns 12-13:
  45 |   assert ex(x);
                   ^
  Error: Unknown identifier x.
  [1]
