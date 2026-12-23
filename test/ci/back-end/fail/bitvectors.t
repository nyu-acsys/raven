  $ dune exec -- raven --shh --counterexamples ./bitvectors.rav
  [Error] File "./bitvectors.rav", line 5, columns 2-2:
  5 | {}
        ^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./bitvectors.rav", line 4, columns 10-35:
  4 |   ensures bvand(x, y) == bvor(x, y)
                ^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] Counterexample:
    x = 16bv8
    y = 17bv8
  [Error] File "./bitvectors.rav", line 9, columns 2-2:
  9 | {}
        ^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./bitvectors.rav", line 8, columns 10-43:
  8 |   ensures bvlshr(bvshl(x, 1bv8), 1bv8) == x
                ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] Counterexample:
    x = 128bv8
  [Error] File "./bitvectors.rav", line 13, columns 2-2:
  13 | {}
         ^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./bitvectors.rav", line 12, columns 10-25:
  12 |   ensures bvule(x, x + 1)
                 ^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] Counterexample:
    x = 255bv8
  [Error] File "./bitvectors.rav", line 17, columns 2-2:
  17 | {}
         ^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./bitvectors.rav", line 16, columns 10-26:
  16 |   ensures bvslt(x, 128bv8)
                 ^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] Counterexample:
    x = 0bv8
  [Error] File "./bitvectors.rav", line 22, columns 2-2:
  22 | {}
         ^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./bitvectors.rav", line 21, columns 28-61:
  21 |   ensures own(x.bits, n) && bvult(n, 4611686018427387904bv63)
                                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] Possible counterexample:
    n = 4611686018427387904bv63
    x = Ref#1
  [1]
