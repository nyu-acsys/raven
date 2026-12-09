  $ dune exec -- raven --shh --backend=symbolic --only=distinct_halves ./symbolic_backend.rav > failure.out 2>&1
  [1]
  $ grep -c '^Verification Error:' failure.out
  1

  $ dune exec -- raven --shh --backend=symbolic --only=consumed_alias ./symbolic_backend.rav > failure.out 2>&1
  [1]
  $ grep -c '^Verification Error:' failure.out
  1

  $ dune exec -- raven --shh --backend=symbolic --only=havoc_forgets ./symbolic_backend.rav > failure.out 2>&1
  [1]
  $ grep -c '^Verification Error:' failure.out
  1

  $ dune exec -- raven --shh --backend=symbolic --only=consumed_predicate ./symbolic_backend.rav > failure.out 2>&1
  [1]
  $ grep -c '^Verification Error:' failure.out
  1

  $ dune exec -- raven --shh --backend=symbolic --only=read_without_permission ./symbolic_backend.rav > failure.out 2>&1
  [1]
  $ grep -Fc 'Verification Error: Could not assert sufficient permissions to access this field' failure.out
  1

  $ dune exec -- raven --shh --backend=symbolic --only=write_with_partial_permission ./symbolic_backend.rav > failure.out 2>&1
  [1]
  $ grep -Fc 'Verification Error: Could not assert sufficient permissions to assign this field' failure.out
  1

  $ dune exec -- raven --shh --backend=symbolic --only=write_invalid_value ./symbolic_backend.rav > failure.out 2>&1
  [1]
  $ grep -Fc 'Verification Error: The value written may not satisfy the constraint of this field' failure.out
  1
