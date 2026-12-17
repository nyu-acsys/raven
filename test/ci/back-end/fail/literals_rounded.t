  $ dune exec -- raven --shh ./literals_rounded.rav
  [Error] File "./literals_rounded.rav", line 4, columns 2-2:
  4 | {}
        ^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./literals_rounded.rav", line 3, columns 10-36:
  3 |   ensures 0.30000000000000001 == 0.3
                ^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
