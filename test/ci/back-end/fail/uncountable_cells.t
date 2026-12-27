  $ dune exec -- raven --shh ./uncountable_cells.rav
  [Error] File "./uncountable_cells.rav", line 3, columns 18-18:
  3 | module Uncountable : Library.Countable {
                        ^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "lib/library/base_types.rav", line 976, columns 8-22:
  976 |   axiom code_injective()
                ^^^^^^^^^^^^^^
  Related Location: Lemma code_injective inherited from axiom Library.Countable.code_injective.
  [Error] File "lib/library/base_types.rav", line 977, columns 75-81:
  977 |     ensures forall x: T, y: T :: {code(x), code(y)} code(x) == code(y) ==> x == y
                                                                                   ^^^^^^
  Related Location: This assertion may not hold.
  [1]
