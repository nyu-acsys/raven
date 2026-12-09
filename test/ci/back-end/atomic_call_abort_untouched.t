  $ dune exec -- raven --shh ./atomic_call_abort_untouched.rav
  Verification successful.

  $ dune exec -- raven --shh --backend=symbolic ./atomic_call_abort_untouched.rav
  Verification successful.

The abort frames the changed field against its snapshot at the one owned cell.

  $ dune exec -- raven --shh --only=restores --verbosity=debug ./atomic_call_abort_untouched.rav > /dev/null 2>&1
  $ grep -Fq '(FieldUtils$d.heapChunkValid $scalar$Chunk' log.smt2
  $ grep -F '(FieldUtils$d.frameHeap ' log.smt2
  [1]

An abort also frames two disjoint cells of the same field pointwise.

  $ dune exec -- raven --shh --only=restores_two_keys --verbosity=debug ./atomic_call_abort_untouched.rav > /dev/null 2>&1
  $ grep -Fq '(FieldUtils$d.heapChunkValid $scalar$Chunk' log.smt2
  $ grep -F '(FieldUtils$d.frameHeap ' log.smt2
  [1]
