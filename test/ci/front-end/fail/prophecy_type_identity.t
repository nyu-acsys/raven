  $ dune exec -- raven --shh ./prophecy_type_identity.rav
  [Error] File "./prophecy_type_identity.rav", line 5, columns 6-7:
  5 |   one(p);
            ^
  Type Error: Expected an expression of type
    Proph[Int, 1]
  but found an expression of type
    Proph[Int].
  [Error] File "./prophecy_type_identity.rav", line 9, columns 7-8:
  9 |   many(q);
             ^
  Type Error: Expected an expression of type
    Proph[Int]
  but found an expression of type
    Proph[Int, 1].
  [Error] File "./prophecy_type_identity.rav", line 14, columns 13-14:
  14 |   nested_one(p);
                    ^
  Type Error: Expected an expression of type
    Map[Int, Proph[Int, 1]]
  but found an expression of type
    Map[Int, Proph[Int]].
  [Error] File "./prophecy_type_identity.rav", line 20, columns 2-3:
  20 |   p, v := new Proph[Int, 1];
         ^
  Type Error: Expected an expression of type
    Proph[Int, 1]
  but found an expression of type
    Proph[Int].
  [Error] File "./prophecy_type_identity.rav", line 30, columns 9-10:
  30 |   accept(x);
                ^
  Type Error: Expected an expression of type
    Box[Proph[Int, 1]].Wrapped
  but found an expression of type
    Box[Proph[Int]].Wrapped.
  [1]
