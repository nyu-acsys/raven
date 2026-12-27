  $ dune exec -- raven --shh ./new_aliasing_fields.rav
  [Error] File "./new_aliasing_fields.rav", line 13, columns 32-33:
  13 |     val e: Ref := new(X.f: 1, Y.f: 2);
                                       ^
  Type Error: Field Parameters.Y.f may be the same field as Parameters.X.f, which this `new` also initializes.
  [Error] File "./new_aliasing_fields.rav", line 22, columns 32-33:
  22 |     val e: Ref := new(A.f: 1, B.f: x);
                                       ^
  Type Error: Field Op[Types.X].f may be the same field as Op[Int].f, which this `new` also initializes.
  [Error] File "./new_aliasing_fields.rav", line 29, columns 37-38:
  29 |     val e: Ref := new(X.f: 1, Global.h: 2);
                                            ^
  Type Error: Field Global.h may be the same field as Renaming.X.f, which this `new` also initializes.
  [Error] File "./new_aliasing_fields.rav", line 38, columns 35-36:
  38 |     val e: Ref := new(a: 1, Global.h: 2);
                                          ^
  Type Error: Field Global.h may be the same field as Outside.a, which this `new` also initializes.
  [Error] File "./new_aliasing_fields.rav", line 58, columns 2-20:
  58 |   field b = Global.h
         ^^^^^^^^^^^^^^^^^^
  Type Error: Field b may be the same field as a, but different fields of an interface must stay different.
  [Error] File "./new_aliasing_fields.rav", line 63, columns 2-15:
  63 |   field b = Y.f
         ^^^^^^^^^^^^^
  Type Error: Field b may be the same field as a, but different fields of an interface must stay different.
  [Error] File "./new_aliasing_fields.rav", line 67, columns 2-13:
  67 |   field a = b
         ^^^^^^^^^^^
  Type Error: Field a may be the same field as b, but different fields of an interface must stay different.
  [Error] File "./new_aliasing_fields.rav", line 88, columns 2-19:
  88 |   field a = Inner.x
         ^^^^^^^^^^^^^^^^^
  Type Error: Field a may be the same field as one in a module of the interface, but different fields of an interface must stay different.
  [Error] File "./new_aliasing_fields.rav", line 94, columns 2-15:
  94 |   field a = C.v
         ^^^^^^^^^^^^^
  Type Error: Field a may be the same field as one in a module of the interface, but different fields of an interface must stay different.
  [Error] File "./new_aliasing_fields.rav", line 119, columns 42-43:
  119 |     val e: Ref := new(Hidden.a: 1, Global.h: 2);
                                                  ^
  Type Error: Field Global.h is initialized twice in this `new`.
  [Error] File "./new_aliasing_fields.rav", line 150, columns 41-42:
  150 |     val e: Ref := new(OfInt.v: 1, Direct.f: 2);
                                                 ^
  Type Error: Field IntCell[Int].f may be the same field as HiddenCells.Cells[Int].v, which this `new` also initializes.
  [1]
