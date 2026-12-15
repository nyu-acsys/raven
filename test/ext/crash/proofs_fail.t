  $ dune exec -- raven --shh --extension crash ./proofs_fail.rav
  [Error] File "./proofs_fail.rav", line 19, columns 4-21:
  19 |     Disk.write(1, v);
           ^^^^^^^^^^^^^^^^^
  Verification Error: A crash here may violate the crash condition.
  [Error] File "./proofs_fail.rav", line 14, columns 12-20:
  14 |     crashes blocks()
                   ^^^^^^^^
  Related Location: This crash condition may not hold.
  [Error] File "./proofs_fail.rav", line 14, columns 12-20:
  14 |     crashes blocks()
                   ^^^^^^^^
  Related Location: This predicate may not hold.
  [Error] File "./proofs_fail.rav", line 35, columns 6-23:
  35 |       Disk.write(1, i);
             ^^^^^^^^^^^^^^^^^
  Verification Error: A crash here may violate the crash condition.
  [Error] File "./proofs_fail.rav", line 27, columns 12-20:
  27 |     crashes blocks()
                   ^^^^^^^^
  Related Location: This crash condition may not hold.
  [Error] File "./proofs_fail.rav", line 27, columns 12-20:
  27 |     crashes blocks()
                   ^^^^^^^^
  Related Location: This predicate may not hold.
  [Error] File "./proofs_fail.rav", line 53, columns 4-21:
  53 |     Disk.write(1, 0);
           ^^^^^^^^^^^^^^^^^
  Verification Error: A crash here may violate the crash condition.
  [Error] File "./proofs_fail.rav", line 48, columns 12-18:
  48 |     crashes zero()
                   ^^^^^^
  Related Location: This crash condition may not hold.
  [Error] File "./proofs_fail.rav", line 48, columns 12-18:
  48 |     crashes zero()
                   ^^^^^^
  Related Location: This predicate may not hold.
  [Error] File "./proofs_fail.rav", line 77, columns 4-11:
  77 |     set(7);
           ^^^^^^^
  Verification Error: A crash after this call commits may violate the crash condition.
  [Error] File "./proofs_fail.rav", line 73, columns 12-20:
  73 |     crashes blocks()
                   ^^^^^^^^
  Related Location: This crash condition may not hold.
  [Error] File "./proofs_fail.rav", line 73, columns 12-20:
  73 |     crashes blocks()
                   ^^^^^^^^
  Related Location: This predicate may not hold.
  [Error] File "./proofs_fail.rav", line 88, columns 24-29:
  88 |     crash with { assert false; fold blocks(); }
                               ^^^^^
  Verification Error: This assertion may be violated.
  [1]
