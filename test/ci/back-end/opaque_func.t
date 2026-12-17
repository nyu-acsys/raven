  $ dune exec -- raven --shh ./opaque_func.rav
  Verification successful.
  $ dune exec -- raven --shh --backend=symbolic ./opaque_func.rav
  Verification successful.
  $ dune exec -- raven --shh --shared-solver ./opaque_func.rav
  Verification successful.
