  $ dune exec -- raven --shh ./ghost_family_twice.rav
  [Error] File "./ghost_family_twice.rav", line 12, columns 2-35:
  12 |   Counts.alloc(e, { i: Int :: 0 });
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: A precondition may not hold for this call.
  [Error] File "lib/library/array.rav", line 35, columns 13-32:
  35 |     requires own(e.unused, true)
                    ^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "./ghost_family_twice.rav", line 16, columns 2-35:
  16 |   Counts.alloc(e, { i: Int :: 0 });
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: A precondition may not hold for this call.
  [Error] File "lib/library/array.rav", line 35, columns 13-32:
  35 |     requires own(e.unused, true)
                    ^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
