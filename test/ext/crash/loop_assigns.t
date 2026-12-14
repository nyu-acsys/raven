  $ dune exec -- raven --shh --extension crash ./loop_assigns.rav
  [Error] File "./loop_assigns.rav", line 14, columns 14-59:
  14 |       crashes exists v: Int :: own(loc(0).blk, v) && v <= i
                     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: The crash condition mentions i, which the loop assigns.
  [1]
