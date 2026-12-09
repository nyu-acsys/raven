  $ dune exec -- raven --shh --backend=symbolic ./symbolic_backend.rav
  Verification successful.

  $ dune exec -- raven --shh ./symbolic_backend.rav
  Verification successful.

The branch budget applies to each feasibility check and is restored for proof checks.

  $ dune exec -- raven --shh --backend=symbolic --only=branch_suffix --branch-timeout=7 --smt-timeout=5000 --verbosity=debug ./symbolic_backend.rav > /dev/null 2>&1
  $ grep -Fc '(set-option :timeout 7)' log.smt2
  2
  $ grep -Fc '(set-option :timeout 5000)' log.smt2
  3
  $ grep -Fc '(check-sat-assuming ' log.smt2
  6

With feasibility checks disabled, proof checks still run on both arms.

  $ dune exec -- raven --shh --backend=symbolic --only=branch_suffix --branch-timeout=0 --verbosity=debug ./symbolic_backend.rav > /dev/null 2>&1
  $ grep -Fc '(check-sat-assuming ' log.smt2
  4
