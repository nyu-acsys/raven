  $ dune exec -- raven --shh ./atomic_private_post.rav
  [Error] File "./atomic_private_post.rav", line 19, columns 1-1:
  19 | }
        ^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./atomic_private_post.rav", line 10, columns 10-20:
  10 |   ensures r == a + 1
                 ^^^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "./atomic_private_post.rav", line 32, columns 2-11:
  32 |   return v;
         ^^^^^^^^^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "./atomic_private_post.rav", line 24, columns 10-20:
  24 |   ensures r == a + 1
                 ^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
