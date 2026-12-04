  $ dune exec -- raven --shh ./frac_witness_fallback_insufficient.rav
  [Error] File "./frac_witness_fallback_insufficient.rav", line 14, columns 2-25:
  14 |   val b := cas(x.f, 1, 2)
         ^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: A precondition may not hold for this call.
  [Error] File "./frac_witness_fallback_insufficient.rav", line 14, columns 2-25:
  14 |   val b := cas(x.f, 1, 2)
         ^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: No witness could be computed for $bind_q&1, so the value of the instance held since line 12 was used.
  [Error] File "lib/library/atomics.rav", line 57, columns 13-29:
  57 |     requires own(x.A.f, v, q) && (v == old_val ? q == 1.0 : q > 0)
                    ^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
