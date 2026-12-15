  $ dune exec -- raven --shh --extension crash ./crash_from_nested.rav
  [Error] File "./crash_from_nested.rav", line 24, columns 28-73:
  24 |     crash with { crash from forall r: Int :: r == 0 ==> all_inv(cs[r], r); }
                                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: crash from cannot merge this quantifier into the one of the crash part, whose guard must fix each variable of this one by an equation.
  [1]
