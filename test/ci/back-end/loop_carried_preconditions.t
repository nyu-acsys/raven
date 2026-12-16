  $ dune exec -- raven --shh ./loop_carried_preconditions.rav
  [Error] File "./loop_carried_preconditions.rav", line 41, columns 11-16:
  41 |     assert k > 0;
                  ^^^^^
  Verification Error: This assertion may be violated.
  [1]
