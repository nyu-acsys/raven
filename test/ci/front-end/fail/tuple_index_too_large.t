  $ dune exec -- raven --shh ./tuple_index_too_large.rav
  [Error] File "./tuple_index_too_large.rav", line 3, columns 16-16:
  3 |   ensures (1, 2)#99999999999999999999 == 2
                      ^
  Syntax Error: The number 99999999999999999999 is too large here.
  [1]
