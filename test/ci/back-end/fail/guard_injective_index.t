  $ dune exec -- raven --shh ./guard_injective_index.rav
  [Error] File "./guard_injective_index.rav", line 13, column 11 to line 14, column 47:
  13 |   requires forall p: Int, b: Int :: {loc(b), lks[p]}
                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: Could not prove the injectivity of the index expression for this iterated separating conjunction.
  [1]
