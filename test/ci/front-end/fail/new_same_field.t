  $ dune exec -- raven --shh ./new_same_field.rav
  [Error] File "./new_same_field.rav", line 12, columns 26-27:
  12 |   val e: Ref := new(f: 1, f: 2);
                                 ^
  Type Error: Field f is initialized twice in this `new`.
  [Error] File "./new_same_field.rav", line 16, columns 26-27:
  16 |   val e: Ref := new(f: 1, g: 2);
                                 ^
  Type Error: Field f is initialized twice in this `new`.
  [Error] File "./new_same_field.rav", line 20, columns 30-31:
  20 |   val e: Ref := new(A.f: 1, B.f: 2);
                                     ^
  Type Error: Field Op[Int].f is initialized twice in this `new`.
  [1]
