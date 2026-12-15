  $ dune exec -- raven --shh --extension crash ./durable_pred_body.rav
  [Error] File "./durable_pred_body.rav", line 6, columns 27-28:
  6 |     exists v: Int :: own(x.f, v)
                                 ^
  Type Error: The body of a durable predicate must be durable, but the field M.f is not durable (through the predicate p).
  [1]
