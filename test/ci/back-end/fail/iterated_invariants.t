  $ dune exec -- raven --shh --only=extend iterated_invariants.rav
  [Error] File "iterated_invariants.rav", line 11, columns 1-1:
  11 | }
        ^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "iterated_invariants.rav", line 9, columns 48-61:
  9 |   ensures forall j: Int :: 0 <= j && j <= n ==> tag(xs[j], j)
                                                      ^^^^^^^^^^^^^
  Related Location: This predicate may not hold.
  [1]

  $ dune exec -- raven --shh --backend=symbolic --only=extend iterated_invariants.rav > failure.out 2>&1
  [1]
  $ grep -Fc 'Verification Error: A postcondition may not hold at this return point' failure.out
  1

  $ dune exec -- raven --shh --only=Indexed.outside_image iterated_invariants.rav > failure.out 2>&1
  [1]
  $ grep -Fq 'Verification Error: This assertion may not hold: insufficient permissions' failure.out

  $ dune exec -- raven --shh --backend=symbolic --only=Indexed.outside_image iterated_invariants.rav > failure.out 2>&1
  [1]
  $ grep -Fq 'Verification Error: This assertion may not hold: insufficient permissions' failure.out
