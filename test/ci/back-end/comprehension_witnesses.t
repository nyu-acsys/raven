  $ dune exec -- raven --shh comprehension_witnesses.rav
  Verification successful.

The range witness reads the field heap through a helper's map argument.

  $ dune exec -- raven --shh --backend=symbolic comprehension_witnesses.rav
  Verification successful.
