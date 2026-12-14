  $ dune exec -- raven --shh --extension crash ./loops_fail.rav
  [Error] File "./loops_fail.rav", line 16, columns 6-27:
  16 |       Disk.write(0, i + 1);
             ^^^^^^^^^^^^^^^^^^^^^
  Verification Error: A crash here may violate the crash condition.
  [Error] File "./loops_fail.rav", line 9, columns 12-67:
  9 |     crashes exists v: Int :: own(loc(0).blk, v) && 0 <= v && v <= m
                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This crash condition may not hold.
  [Error] File "./loops_fail.rav", line 9, columns 61-67:
  9 |     crashes exists v: Int :: own(loc(0).blk, v) && 0 <= v && v <= m
                                                                   ^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "./loops_fail.rav", line 27, column 4 to line 33, column 5:
  27 |     while (i < k)
           ^^^^^^^^^^^^^
  Verification Error: A crash while this loop runs may violate the crash condition.
  [Error] File "./loops_fail.rav", line 24, columns 12-67:
  24 |     crashes exists v: Int :: own(loc(0).blk, v) && 0 <= v && v <= m
                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This crash condition may not hold.
  [Error] File "./loops_fail.rav", line 24, columns 61-67:
  24 |     crashes exists v: Int :: own(loc(0).blk, v) && 0 <= v && v <= m
                                                                    ^^^^^^
  Related Location: This assertion may not hold.
  [1]
