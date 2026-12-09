  $ dune exec -- raven --shh --backend=symbolic --only=write_with_fraction ./symbolic_quantified_fields.rav > failure.out 2>&1
  [1]
  $ grep -Fc 'Verification Error: Could not assert sufficient permissions to assign this field' failure.out
  1

  $ dune exec -- raven --shh --backend=symbolic --only=exhale_with_missing_point ./symbolic_quantified_fields.rav > failure.out 2>&1
  [1]
  $ grep -c '^Verification Error:' failure.out
  1

  $ dune exec -- raven --shh --backend=symbolic --only=read_after_exhale ./symbolic_quantified_fields.rav > failure.out 2>&1
  [1]
  $ grep -Fc 'Verification Error: Could not assert sufficient permissions to access this field' failure.out
  1

  $ dune exec -- raven --shh --backend=symbolic --only=noninjective ./symbolic_quantified_fields.rav > failure.out 2>&1
  [1]
  $ grep -c '^Verification Error:.*injectiv' failure.out
  1

  $ dune exec -- raven --shh --backend=symbolic --only=PartialImage.outside_image ./symbolic_quantified_fields.rav > failure.out 2>&1
  [1]
  $ grep -Fc 'Verification Error: Could not assert sufficient permissions to access this field' failure.out
  1
