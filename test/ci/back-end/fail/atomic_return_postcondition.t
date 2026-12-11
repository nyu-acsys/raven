  $ dune exec -- raven --shh ./atomic_return_postcondition.rav
  [Error] File "./atomic_return_postcondition.rav", line 15, columns 2-9:
  15 |   return;
         ^^^^^^^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./atomic_return_postcondition.rav", line 10, columns 10-15:
  10 |   ensures false
                 ^^^^^
  Related Location: This assertion may not hold.
  [1]
