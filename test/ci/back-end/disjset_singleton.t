  $ dune exec -- raven --shh --verbosity=debug disjset_singleton.rav > raven.out 2>&1
  $ tr -d '\r' < raven.out | grep -Fxq 'Verification successful.'

Two singleton chunks compare their elements. A transfer of a singleton to or
from an arbitrary set updates only that element.

  $ grep -Fq '(not (= (+ i^1 1) (+ j^1 1)))' log.smt2
  $ grep -Fq 'i^1 true))' log.smt2
  $ grep -Fq 'i^1 false))' log.smt2
