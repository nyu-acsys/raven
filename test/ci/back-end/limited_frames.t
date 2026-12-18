  $ dune exec -- raven --shh ./limited_frames.rav
  [Error] File "./limited_frames.rav", line 24, columns 9-53:
  24 |   assert sum(b, n) == b[n] + a[n - 1] + sum(a, n - 2);
                ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [1]
  $ dune exec -- raven --shh --backend=symbolic ./limited_frames.rav
  [Error] File "./limited_frames.rav", line 24, columns 9-53:
  24 |   assert sum(b, n) == b[n] + a[n - 1] + sum(a, n - 2);
                ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [1]
