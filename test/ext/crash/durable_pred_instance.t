  $ dune exec -- raven --shh --extension crash ./durable_pred_instance.rav
  [Error] File "./durable_pred_instance.rav", line 9, columns 7-8:
  9 |   pred p(x: Ref) {
             ^
  Type Error: Predicate p has other modifiers than interface R declares for it.
  [1]
