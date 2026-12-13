  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=matching_keys --verbosity=debug symbolic_joins.rav > join.out 2>&1
  $ grep -Fc 'Joined symbolic paths at' log.smt2
  1

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=different_keys --verbosity=debug symbolic_joins.rav > fallback.out 2>&1
  $ grep -Fc 'Joined symbolic paths at' log.smt2
  0
  [1]

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=dead_arm symbolic_joins.rav
  Verification successful.

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=opposite_facts symbolic_joins.rav > failure.out 2>&1
  [1]
  $ grep -F 'Verification Error: This assertion may be violated.' failure.out
  Verification Error: This assertion may be violated.

Nested conditionals join from the inside out.

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=nested_arms --verbosity=debug symbolic_joins.rav > nested.out 2>&1
  $ grep -Fc 'Joined symbolic paths at' log.smt2
  2

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=nested_cut --verbosity=debug symbolic_joins.rav > cut.out 2>&1
  $ grep 'Joined symbolic paths at cut' log.smt2 | sed 's/.*(\([0-9]*\) paths).*/\1/'
  3

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=failing_cut symbolic_joins.rav > failure.out 2>&1
  [1]
  $ grep -F "Verification Error: The cut's assertion may not hold." failure.out
  Verification Error: The cut's assertion may not hold.

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=retired_guards --verbosity=debug symbolic_joins.rav > failure.out 2>&1
  [1]
  $ grep -F 'Verification Error: This assertion may be violated.' failure.out
  Verification Error: This assertion may be violated.
  $ grep -c 'Joined symbolic paths at .*\.rav:' log.smt2
  2

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=retired_guards_at_scoped_cut symbolic_joins.rav > failure.out 2>&1
  [1]
  $ grep -F 'Verification Error: This assertion may be violated.' failure.out | sort -u
  Verification Error: This assertion may be violated.

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=restored_guard_after_scoped_cut --verbosity=debug symbolic_joins.rav > cut.out 2>&1
  $ grep -Fc 'Joined symbolic paths at' log.smt2
  1

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=transient_key_equality --verbosity=debug symbolic_joins.rav > cut.out 2>&1
  $ grep 'Joined symbolic paths at' log.smt2 | sed 's/.*(\([0-9]*\) paths).*/\1/'
  2

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=pruned_arm_before_cut --verbosity=debug symbolic_joins.rav > cut.out 2>&1
  $ grep -Fc 'Retrying symbolic execution without joins before cuts' log.smt2
  1

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=join_after_cut --verbosity=debug symbolic_joins.rav > cut.out 2>&1
  $ grep -Fc 'Joined symbolic paths at' log.smt2
  1

An arm that changes quantified resources joins into a heap version selected by the
branch condition.

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=quantified_arm --verbosity=debug symbolic_joins.rav > quantified.out 2>&1
  $ grep -Fc 'Joined symbolic paths at' log.smt2
  1

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --only=quantified_arm_value symbolic_joins.rav > failure.out 2>&1
  [1]
  $ grep -F 'Verification Error: This assertion may be violated.' failure.out
  Verification Error: This assertion may be violated.
