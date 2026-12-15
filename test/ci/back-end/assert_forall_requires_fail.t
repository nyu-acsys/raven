  $ dune exec -- raven --shh ./assert_forall_requires_fail.rav
  [Error] File "./assert_forall_requires_fail.rav", line 18, columns 51-55:
  18 |   assert forall x: Ref :: x in s ==> q(x) requires p(x) with {
                                                          ^^^^
  Verification Error: This assertion may not hold: insufficient permissions.
  [Error] File "./assert_forall_requires_fail.rav", line 18, columns 51-55:
  18 |   assert forall x: Ref :: x in s ==> q(x) requires p(x) with {
                                                          ^^^^
  Related Location: This predicate may not hold.
  [Error] File "./assert_forall_requires_fail.rav", line 27, columns 37-41:
  27 |   assert forall x: Ref :: x in s ==> q(x) requires p(x) with {}
                                            ^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./assert_forall_requires_fail.rav", line 27, columns 37-41:
  27 |   assert forall x: Ref :: x in s ==> q(x) requires p(x) with {}
                                            ^^^^
  Related Location: This predicate may not hold.
  [Error] File "./assert_forall_requires_fail.rav", line 38, columns 4-14:
  38 |     fold q(x);
           ^^^^^^^^^^
  Verification Error: Failed to fold predicate. The body of the predicate may not hold at this point.
  [Error] File "./assert_forall_requires_fail.rav", line 5, columns 49-54:
  5 | pred q(x: Ref) { exists v: Int :: own(x.f, v) && v > 0 }
                                                       ^^^^^
  Related Location: This assertion may not hold.
  [Error] File "./assert_forall_requires_fail.rav", line 50, columns 9-13:
  50 |   assert p(y);
                ^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./assert_forall_requires_fail.rav", line 50, columns 9-13:
  50 |   assert p(y);
                ^^^^
  Related Location: This predicate may not hold.
  [Error] File "./assert_forall_requires_fail.rav", line 61, columns 11-22:
  61 |     assert own(r.f, 1);
                  ^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./assert_forall_requires_fail.rav", line 61, columns 11-22:
  61 |     assert own(r.f, 1);
                  ^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
