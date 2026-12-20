  $ dune exec -- raven --shh --typeonly ./trigger_patterns.rav
  [Error] File "./trigger_patterns.rav", line 8, columns 29-46:
  8 |   requires forall x: Int :: {0 < x && h(x) > 0} h(x) == 1
                                   ^^^^^^^^^^^^^^^^^
  Type Error: This trigger contains the connective &&, which the solver cannot match on.
  [Error] File "./trigger_patterns.rav", line 12, columns 29-47:
  12 |   requires forall x: Int :: {(0 < x ? h(x) : 0)} h(x) == 1
                                    ^^^^^^^^^^^^^^^^^^
  Type Error: This trigger contains a conditional, which the solver cannot match on.
  [Error] File "./trigger_patterns.rav", line 16, columns 29-39:
  16 |   requires forall x: Int :: {inRange(x)} inRange(x) ==> h(x) == 1
                                    ^^^^^^^^^^
  Type Error: This trigger contains the connective && once inline functions are expanded, which the solver cannot match on.
  [Error] File "./trigger_patterns.rav", line 20, columns 37-51:
  20 |   requires forall x: Int, y: Int :: {h(first(x, y))} h(x) == y
                                            ^^^^^^^^^^^^^^
  Type Error: This trigger does not mention the variable y once inline functions are expanded.
  [Error] File "./trigger_patterns.rav", line 28, columns 29-44:
  28 |   requires forall x: Int :: {laterInRange(x)} laterInRange(x) ==> h(x) == 1
                                    ^^^^^^^^^^^^^^^
  Type Error: This trigger contains the connective && once inline functions are expanded, which the solver cannot match on.
  [1]
