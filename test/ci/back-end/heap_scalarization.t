  $ dune exec -- raven --shh heap_scalarization.rav
  Verification successful.

Two full chunks of one field are disjoint, so the write and the frame read use
scalar chunks and need no heap update.

  $ dune exec -- raven --shh --verbosity=debug --only=inferred_disjoint heap_scalarization.rav > /dev/null 2>&1
  $ grep -Fq '$scalar$Chunk' log.smt2
  $ grep -F '(store ' log.smt2
  [1]

Repeated reads of one key use scalar values, including across a conditional
join and after the heap is reconstructed by a cut.

  $ for member in same_key_updates singleton_guarded singleton_tuple_key finite_support_join; do
  >   dune exec -- raven --shh --verbosity=debug --only="$member" heap_scalarization.rav > /dev/null 2>&1 || exit 1
  >   grep -Fq '$scalar$Chunk' log.smt2 || exit 1
  >   if grep -Fq '(store ' log.smt2; then echo "Unexpected store in $member"; fi
  > done

A write that may target either tracked key is read back through an alias test on
the written key, so no heap update remains.

  $ dune exec -- raven --shh --verbosity=debug --only=unresolved_update heap_scalarization.rav > /dev/null 2>&1
  $ grep -Fq '(= x^1 p^1)' log.smt2
  $ grep -F '(store ' log.smt2
  [1]

Equal integer arguments make the corresponding reference keys congruent.

  $ dune exec -- raven --shh --verbosity=debug --only=congruent_keys heap_scalarization.rav > /dev/null 2>&1
  $ grep -Fq '$scalar$Chunk' log.smt2
  $ grep -Fq '(store ' log.smt2
  [1]

Symbolic lookups need an alias test after a cut retires the equality. Exiting an
arm restores both the earlier equality and the one introduced inside that arm.

  $ has_alias_test () { tr '\n' ' ' < log.smt2 | grep -Eq '\(ite[[:space:]]+\(=[[:space:]]+\(\$Program\.indexed_key'; }
  $ dune exec -- raven --shh --backend=symbolic --verbosity=debug --only=retired_keys heap_scalarization.rav > /dev/null 2>&1
  $ has_alias_test
  $ for member in congruent_keys restored_keys; do
  >   dune exec -- raven --shh --backend=symbolic --verbosity=debug --only="$member" heap_scalarization.rav > /dev/null 2>&1 || exit 1
  >   if has_alias_test; then echo "Unexpected alias test in $member"; fi
  > done
