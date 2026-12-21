  $ dune exec -- raven --shh ./isc_ambient_injectivity.rav
  [Error] File "./isc_ambient_injectivity.rav", line 17, columns 2-73:
  17 |   inhale forall k: Int :: 0 <= k < Seq.length(s) ==> own(s[k].f, 0, 0.5);
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: Could not prove the injectivity of the index expression for this iterated separating conjunction.
  [Error] File "./isc_ambient_injectivity.rav", line 25, columns 2-73:
  25 |   inhale forall k: Int :: 1 <= k < Seq.length(u) ==> own(u[k].f, 0, 0.5);
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: Could not prove the injectivity of the index expression for this iterated separating conjunction.
  [1]
