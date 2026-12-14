  $ dune exec -- raven --shh --extension crash ./crash_part_volatile.rav
  [Error] File "./crash_part_volatile.rav", line 11, columns 18-21:
  11 |     crashes own(c.cnt, 0) with c.tok
                         ^^^
  Type Error: A crash condition must be durable, but the field Volatile.cnt is not durable.
  [1]
