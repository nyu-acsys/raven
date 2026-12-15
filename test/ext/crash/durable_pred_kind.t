  $ dune exec -- raven --shh --extension crash ./durable_pred_kind.rav
  [Error] File "./durable_pred_kind.rav", line 3, columns 15-16:
  3 |   durable func f(x: Int) returns (r: Int) {
                     ^
  Type Error: Only a predicate can be declared durable.
  [1]
