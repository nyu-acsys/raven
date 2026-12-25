  $ dune exec -- raven --shh --extension crash ./lock_fail.rav
  [Error] File "./lock_fail.rav", line 25, columns 12-19:
  25 |     crashes block() with l.tok lent l.out
                   ^^^^^^^
  Verification Error: The invariant may not entail its crash part.
  [Error] File "./lock_fail.rav", line 14, columns 11-17:
  14 |     exists v: Int :: own(loc(0).blk, v) && v >= 0
                  ^^^^^^
  Related Location: No witness could be computed for v, so the value of the instance held since line 27 was used.
  [Error] File "./lock_fail.rav", line 14, columns 21-39:
  14 |     exists v: Int :: own(loc(0).blk, v) && v >= 0
                            ^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "./lock_fail.rav", line 54, columns 6-23:
  54 |       lend lock_inv(l);
             ^^^^^^^^^^^^^^^^^
  Verification Error: This loan may be outstanding on return, which the procedure does not declare with lends.
  [Error] File "./lock_fail.rav", line 66, columns 4-21:
  66 |     lend lock_inv(l);
           ^^^^^^^^^^^^^^^^^
  Verification Error: The crash part of this invariant may be lent already.
  [Error] File "./lock_fail.rav", line 66, columns 4-21:
  66 |     lend lock_inv(l);
           ^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "./lock_fail.rav", line 67, columns 4-21:
  67 |     fold lock_inv(l);
           ^^^^^^^^^^^^^^^^^
  Verification Error: Failed to fold predicate. The body of the predicate may not hold at this point.
  [Error] File "./lock_fail.rav", line 14, columns 11-17:
  14 |     exists v: Int :: own(loc(0).blk, v) && v >= 0
                  ^^^^^^
  Related Location: No witness could be computed for v, so the value from the unfold at line 65 was used.
  [Error] File "./lock_fail.rav", line 20, columns 22-36:
  20 |     exists b: Bool :: own(l.held, b) && own(l.out, b) && (b ? true : block())
                             ^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "./lock_fail.rav", line 20, columns 40-53:
  20 |     exists b: Bool :: own(l.held, b) && own(l.out, b) && (b ? true : block())
                                               ^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "./lock_fail.rav", line 88, columns 4-21:
  88 |     Disk.write(0, 1);
           ^^^^^^^^^^^^^^^^^
  Verification Error: A crash here may violate the crash condition.
  [Error] File "./lock_fail.rav", line 86, columns 4-15:
  86 |     acquire(l);
           ^^^^^^^^^^^
  Related Location: The crash part of this loan may not hold.
  [Error] File "./lock_fail.rav", line 14, columns 11-17:
  14 |     exists v: Int :: own(loc(0).blk, v) && v >= 0
                  ^^^^^^
  Related Location: No witness could be computed for v, so the value of the instance held since line 87 was used.
  [Error] File "./lock_fail.rav", line 14, columns 43-49:
  14 |     exists v: Int :: own(loc(0).blk, v) && v >= 0
                                                  ^^^^^^
  Related Location: This assertion may not hold.
  [1]
