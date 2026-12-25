  $ dune exec -- raven --shh --strict ./assume_inhale.rav
  [Warning] File "./assume_inhale.rav", line 7, columns 2-15:
  7 |   assume v > 0;
        ^^^^^^^^^^^^^
  the assertion of this `assume` statement will be assumed for verification purposes, not checked
  [Warning] File "./assume_inhale.rav", line 13, columns 2-21:
  13 |   inhale own(x.f, 0);
         ^^^^^^^^^^^^^^^^^^^
  the assertion of this `inhale` statement will be assumed for verification purposes, not checked
  [Warning] File "./assume_inhale.rav", line 22, columns 6-19:
  22 |       assume false;
             ^^^^^^^^^^^^^
  the assertion of this `assume` statement will be assumed for verification purposes, not checked
  [Warning] File "./assume_inhale.rav", line 33, columns 4-18:
  33 |     assume i != 5;
           ^^^^^^^^^^^^^^
  the assertion of this `assume` statement will be assumed for verification purposes, not checked
  [Warning] File "./assume_inhale.rav", line 47, columns 4-18:
  47 |     assume x == y;
           ^^^^^^^^^^^^^^
  the assertion of this `assume` statement will be assumed for verification purposes, not checked
  Verification successful.
