  $ dune exec -- raven --shh ./namespace_instance_reassigned.rav
  [Error] File "./namespace_instance_reassigned.rav", line 31, columns 7-14:
  31 | module Applied = Worker[Actual]
              ^^^^^^^
  Type Error: Cannot establish invariant namespace separation between cell and Actual.shared.
  [Error] File "./namespace_instance_reassigned.rav", line 27, columns 4-15:
  27 |     P.touch(x);
           ^^^^^^^^^^^
  Related Location: This generic check requires the namespaces to be disjoint.
  [1]
