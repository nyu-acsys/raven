  $ dune exec -- raven --shh --extension crash ./crash_part_proof_fail.rav
  [Error] File "./crash_part_proof_fail.rav", line 11, columns 13-48:
  11 |       assert exists v: Int :: own(loc(1).blk, v);
                    ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./crash_part_proof_fail.rav", line 11, columns 30-48:
  11 |       assert exists v: Int :: own(loc(1).blk, v);
                                     ^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
