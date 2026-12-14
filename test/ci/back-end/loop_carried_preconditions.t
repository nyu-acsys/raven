  $ dune exec -- raven --shh ./loop_carried_preconditions.rav
  [Error] File "./loop_carried_preconditions.rav", line 36, columns 11-16:
  36 |     assert k > 0;
                  ^^^^^
  Verification Error: This assertion may be violated.
  [1]
