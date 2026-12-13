  $ dune exec -- raven --shh ./atomic_call_abort_refold.rav
  Verification successful.

  $ dune exec -- raven --shh --backend=symbolic ./atomic_call_abort_refold.rav
  Verification successful.
