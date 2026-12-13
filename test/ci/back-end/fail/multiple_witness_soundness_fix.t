  $ dune exec -- raven --shh multiple_witness_soundness_fix.rav
  [Error] File "multiple_witness_soundness_fix.rav", line 27, columns 4-20:
  27 |     fold is_list(r);
           ^^^^^^^^^^^^^^^^
  Verification Error: Failed to fold predicate. The body of the predicate may not hold at this point.
  [Error] File "multiple_witness_soundness_fix.rav", line 11, columns 11-17:
  11 |     exists l: Ref ::
                  ^^^^^^
  Related Location: No witness could be computed for l, so it was treated as an arbitrary value.
  [Error] File "multiple_witness_soundness_fix.rav", line 11, columns 11-17:
  11 |     exists l: Ref ::
                  ^^^^^^
  Related Location: No witness could be computed for l, so the value of the instance held since line 19 was used.
  [Error] File "multiple_witness_soundness_fix.rav", line 12, columns 19-38:
  12 |         (f1(l) ==> own(n.lock, l, 0.5)) && 
                          ^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "multiple_witness_soundness_fix.rav", line 14, columns 19-45:
  14 |         (f2(l) ==> own(n.agr, Agree.agree(l)))
                          ^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
