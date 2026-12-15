  $ dune exec -- raven --shh --extension crash ./loan_crash_from_fail.rav
  [Error] File "./loan_crash_from_fail.rav", line 40, columns 13-18:
  40 |       assert false;
                    ^^^^^
  Verification Error: This assertion may be violated.
  [1]
