  $ dune exec -- raven --shh ./sealed_set_order.rav
  [Error] File "./sealed_set_order.rav", line 2, columns 50-55:
  2 | func leak(s: FinSet[Int]) returns (r: Int) { Sets.msize(s) }
                                                        ^^^^^
  Error: msize is not accessible here: Sets is an instance of the sealed module Library.SetOrder, which exposes only the members of interface Library.SetOrderSpec.
  [1]
