  $ dune exec -- raven --shh ./literal_unfolding.rav
  Verification successful.

  $ dune exec -- raven --shh --backend=symbolic ./literal_unfolding.rav
  Verification successful.

  $ dune exec -- raven --shh --shared-solver ./literal_unfolding.rav
  Verification successful.
