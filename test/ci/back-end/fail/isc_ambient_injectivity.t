  $ dune exec -- raven --shh ./isc_ambient_injectivity.rav
  [Error] File "./isc_ambient_injectivity.rav", line 16, columns 2-68:
  16 |   inhale forall k: Int :: 0 <= k < Seq.length(s) ==> own(s[k].f, k);
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: Could not prove the injectivity of the index expression for this iterated separating conjunction.
  [Error] File "./isc_ambient_injectivity.rav", line 24, columns 2-68:
  24 |   inhale forall k: Int :: 1 <= k < Seq.length(u) ==> own(u[k].f, k);
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: Could not prove the injectivity of the index expression for this iterated separating conjunction.
  [1]
