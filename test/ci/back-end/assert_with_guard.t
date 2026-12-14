  $ dune exec -- raven --shh ./assert_with_guard.rav
  [Error] File "./assert_with_guard.rav", line 23, columns 44-52:
  23 |   assert forall x: Int :: {f(x)} x >= 0 ==> f(x) > 1 with {
                                                   ^^^^^^^^
  Verification Error: This assertion may be violated.
  [1]
