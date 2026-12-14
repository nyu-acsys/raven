  $ dune exec -- raven --shh --extension crash ./wal_fail.rav
  [Error] File "./wal_fail.rav", line 27, columns 4-25:
  27 |     Disk.write(log1, v1);
           ^^^^^^^^^^^^^^^^^^^^^
  Verification Error: A crash here may violate the crash condition.
  [Error] File "./wal_fail.rav", line 14, columns 12-23:
  14 |     crashes wal_crash()
                   ^^^^^^^^^^^
  Related Location: This crash condition may not hold.
  [Error] File "wal_defs.rav", line 32, columns 51-59:
  32 |       (h == 0 ? d0 == s0 && d1 == s1 : l0 == s0 && l1 == s1)
                                                          ^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "./wal_fail.rav", line 55, columns 4-26:
  55 |     Disk.write(data1, v1);
           ^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: A crash here may violate the crash condition.
  [Error] File "./wal_fail.rav", line 39, columns 12-23:
  39 |     crashes wal_crash()
                   ^^^^^^^^^^^
  Related Location: This crash condition may not hold.
  [Error] File "wal_defs.rav", line 32, columns 28-36:
  32 |       (h == 0 ? d0 == s0 && d1 == s1 : l0 == s0 && l1 == s1)
                                   ^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "./wal_fail.rav", line 68, columns 4-25:
  68 |     Disk.write(log0, v0);
           ^^^^^^^^^^^^^^^^^^^^^
  Verification Error: A crash here may violate the crash condition.
  [Error] File "./wal_fail.rav", line 62, columns 12-23:
  62 |     crashes wal_crash()
                   ^^^^^^^^^^^
  Related Location: This crash condition may not hold.
  [Error] File "wal_defs.rav", line 32, columns 16-24:
  32 |       (h == 0 ? d0 == s0 && d1 == s1 : l0 == s0 && l1 == s1)
                       ^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "wal_defs.rav", line 32, columns 28-36:
  32 |       (h == 0 ? d0 == s0 && d1 == s1 : l0 == s0 && l1 == s1)
                                   ^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "./wal_fail.rav", line 82, columns 4-31:
  82 |     WalFail.commit_early(3, 4);
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: A crash while this call runs may violate the crash condition.
  [Error] File "./wal_fail.rav", line 80, columns 12-41:
  80 |     crashes wal_crash() && contents(3, 4)
                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This crash condition may not hold.
  [Error] File "./wal_fail.rav", line 80, columns 27-41:
  80 |     crashes wal_crash() && contents(3, 4)
                                  ^^^^^^^^^^^^^^
  Related Location: This predicate may not hold.
  [Error] File "./wal_fail.rav", line 89, columns 12-23:
  89 |     crashes wal_crash()
                   ^^^^^^^^^^^
  Verification Error: Recovery may not restart after a crash during recovery: its crash condition may not entail its precondition.
  [Error] File "wal_defs.rav", line 23, columns 4-29:
  23 |     own(loc(hdr).c0, s0, 0.5) && own(loc(hdr).c1, s1, 0.5)
           ^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "wal_defs.rav", line 23, columns 33-58:
  23 |     own(loc(hdr).c0, s0, 0.5) && own(loc(hdr).c1, s1, 0.5)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "wal_defs.rav", line 37, columns 6-26:
  37 |       own(loc(hdr).blk, 0) && own(loc(log0).blk, l0) && own(loc(log1).blk, l1) &&
             ^^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
