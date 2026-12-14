  $ dune exec -- raven --shh --extension crash ./volatile_condition.rav
  [Error] File "./volatile_condition.rav", line 10, columns 27-32:
  10 |     exists v: Int :: own(x.cache, v)
                                  ^^^^^
  Type Error: A crash condition must be durable, but the field Volatile.cache is not durable (through the predicate Volatile.cached).
  [1]
