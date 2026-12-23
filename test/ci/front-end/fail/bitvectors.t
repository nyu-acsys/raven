  $ dune exec -- raven --shh ./bitvectors.rav
  [Error] File "./bitvectors.rav", line 2, columns 19-20:
  2 |   ensures bvule(x, y)
                         ^
  Type Error: Expected an expression of type
    BitVec[63]
  but found an expression of type
    BitVec[8].
  [1]
  $ dune exec -- raven --shh ./bitvector_int.rav
  [Error] File "./bitvector_int.rav", line 2, columns 14-15:
  2 |   ensures x + i == x
                    ^
  Type Error: Expected an expression of type
    BitVec[63]
  but found an expression of type
    Int.
  [1]
  $ dune exec -- raven --shh ./bitvector_operand.rav
  [Error] File "./bitvector_operand.rav", line 2, columns 16-17:
  2 |   ensures bvand(x, x) == x
                      ^
  Type Error: bvand takes bit vectors, but found an expression of type
    Int.
  [1]
  $ dune exec -- raven --shh ./bitvector_arity.rav
  [Error] File "./bitvector_arity.rav", line 2, columns 10-21:
  2 |   ensures bvnot(x, x) == x
                ^^^^^^^^^^^
  Type Error: bvnot takes exactly one argument.
  [1]
  $ dune exec -- raven --shh ./bitvector_width.rav
  [Error] File "./bitvector_width.rav", line 1, columns 15-24:
  1 | lemma empty(x: BitVec[0]) {}
                     ^^^^^^^^^
  Syntax Error: The width of a bit vector is a positive integer.
  [1]
  $ dune exec -- raven --shh ./bitvector_literal.rav
  [Error] File "./bitvector_literal.rav", line 2, columns 10-16:
  2 |   ensures 256bv8 == 0bv8
                ^^^^^^
  Syntax Error: The value 256 does not fit in 8 bits.
  [1]
  $ dune exec -- raven --shh ./bitvector_compare.rav
  [Error] File "./bitvector_compare.rav", line 2, columns 10-11:
  2 |   ensures x < y
                ^
  Type Error: Expected an expression of type
    Int or Real
  but found an expression of type
    BitVec[8].
  [1]
  $ dune exec -- raven --shh ./bitvector_range.rav
  [Error] File "./bitvector_range.rav", line 2, columns 14-17:
  2 |   ensures x + 256 == x
                    ^^^
  Type Error: The value 256 does not fit in 8 bits.
  [1]
