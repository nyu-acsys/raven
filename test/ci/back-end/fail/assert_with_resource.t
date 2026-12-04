  $ dune exec -- raven --shh ./assert_with_resource.rav
  [Error] File "./assert_with_resource.rav", line 14, columns 48-57:
  14 |     assert exists d: List[C.T], u: List[C.T] :: C.p(d, u) with {
                                                       ^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./assert_with_resource.rav", line 14, columns 48-57:
  14 |     assert exists d: List[C.T], u: List[C.T] :: C.p(d, u) with {
                                                       ^^^^^^^^^
  Related Location: This predicate may not hold.
  [Error] File "./assert_with_resource.rav", line 24, columns 26-42:
  24 |   assert exists v: Int :: own(x.f, v, 1.0) with {
                                 ^^^^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./assert_with_resource.rav", line 24, columns 26-42:
  24 |   assert exists v: Int :: own(x.f, v, 1.0) with {
                                 ^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "./assert_with_resource.rav", line 40, columns 9-25:
  40 |   assert own(x.f, 4, 1.0)
                ^^^^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "./assert_with_resource.rav", line 40, columns 9-25:
  40 |   assert own(x.f, 4, 1.0)
                ^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
