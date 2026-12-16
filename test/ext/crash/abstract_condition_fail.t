  $ dune exec -- raven --shh --extension crash ./abstract_condition_fail.rav
  [Error] File "./abstract_condition_fail.rav", line 29, columns 4-11:
  29 |     noop();
           ^^^^^^^
  Verification Error: A precondition may not hold for this call.
  [Error] File "./abstract_condition_fail.rav", line 10, columns 13-19:
  10 |     requires pre(x)
                    ^^^^^^
  Related Location: This predicate may not hold.
  [1]
