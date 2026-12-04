  $ dune exec -- raven --shh ./assert_with_resource_forall.rav
  [Error] File "./assert_with_resource_forall.rav", line 8, column 2 to line 9, column 3:
  8 |   assert forall x: Ref :: x in s ==> own(x.f, 0, 1.0) with {
        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Unsupported Error: A 'with' proof of a universally quantified resource assertion is not supported yet.
  [1]
