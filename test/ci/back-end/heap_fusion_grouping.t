  $ dune exec -- raven --shh ./heap_fusion_grouping.rav
  Verification successful.

Each of the four procedures fuses its pair of transfers, which the debug log of the
lowered program records once per pair.

  $ dune exec -- raven --verbosity=debug ./heap_fusion_grouping.rav > /dev/null 2>&1
  $ grep -c "Fused .*: inhale validity" lowered_output.log
  4

The fused transfers use scalar chunks and check validity at the affected entry.

  $ grep -Fq '$scalar$Chunk' log.smt2
  $ grep -Fq 'as const (Array' log.smt2
  [1]
  $ grep -q 'FieldUtils[$]contents\.valid' log.smt2
  [1]
