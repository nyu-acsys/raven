Only an unsatisfiable negated assertion proves the original assertion.

  $ mkdir solver
  $ cp ../../unit/smt_stub.exe solver/z3
  $ cp ../../unit/smt_stub.exe solver/z3.exe
  $ chmod +x solver/z3 solver/z3.exe
  $ PATH="$PWD/solver:$PATH" RAVEN_TEST_RESPONSE=unsat dune exec -- raven --shh --nostdlib ./smt_unknown.rav
  Verification successful.
  $ PATH="$PWD/solver:$PATH" RAVEN_TEST_RESPONSE=unknown dune exec -- raven --shh --nostdlib ./smt_unknown.rav > vcg-unknown.out 2>&1
  [1]
  $ cat vcg-unknown.out
  [Error] File "./smt_unknown.rav", line 2, columns 16-20:
  2 |   assert known: true;
                      ^^^^
  Verification Error: Assertion 'known': This assertion may be violated.
  $ PATH="$PWD/solver:$PATH" RAVEN_TEST_RESPONSE=unknown dune exec -- raven --shh --nostdlib --backend=symbolic ./smt_unknown.rav > symbolic-unknown.out 2>&1
  [1]
  $ diff -u vcg-unknown.out symbolic-unknown.out
  $ PATH="$PWD/solver:$PATH" RAVEN_TEST_RESPONSE=unknown RAVEN_TEST_REASON=timeout dune exec -- raven --shh --nostdlib ./smt_unknown.rav > vcg-timeout.out 2>&1
  [1]
  $ cat vcg-timeout.out
  [Error] File "./smt_unknown.rav", line 2, columns 16-20:
  2 |   assert known: true;
                      ^^^^
  Verification Error: Assertion 'known': This assertion may be violated. The solver timed out (see --smt-timeout).
  $ PATH="$PWD/solver:$PATH" RAVEN_TEST_RESPONSE=unknown RAVEN_TEST_REASON=timeout dune exec -- raven --shh --nostdlib --backend=symbolic ./smt_unknown.rav > symbolic-timeout.out 2>&1
  [1]
  $ diff -u vcg-timeout.out symbolic-timeout.out
  $ PATH="$PWD/solver:$PATH" RAVEN_TEST_RESPONSE=sat dune exec -- raven --shh --nostdlib ./smt_unknown.rav
  [Error] File "./smt_unknown.rav", line 2, columns 16-20:
  2 |   assert known: true;
                      ^^^^
  Verification Error: Assertion 'known': This assertion may be violated.
  [1]
  $ PATH="$PWD/solver:$PATH" RAVEN_TEST_RESPONSE=unexpected dune exec -- raven --shh --nostdlib ./smt_unknown.rav
  [Error] Internal Error: Z3 returned unexpected output while checking this proof obligation: unexpected (re-run with --verbosity=debug to inspect log.smt2)
  [1]
