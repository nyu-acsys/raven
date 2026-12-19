  $ dune exec -- raven --shh ./ghost_resolution.rav
  [Error] File "./ghost_resolution.rav", line 11, columns 19-20:
  11 |   Proph.resolve(p, v + 1);
                          ^
  Type Error: This expression reads ghost state, so it can only be used inside a ghost block, spec, or ghost-typed field.
  [Error] File "./ghost_resolution.rav", line 20, columns 5-6:
  20 |   p, v := new Proph[Int, 1];
            ^
  Type Error: The prediction of a prophecy can only be assigned to a ghost variable.
  [Error] File "./ghost_resolution.rav", line 33, columns 6-26:
  33 |       Proph.resolve(p, 1);
             ^^^^^^^^^^^^^^^^^^^^
  Type Error: Proph.resolve(...) is a program statement, which ghost code cannot execute.
  [Error] File "./ghost_resolution.rav", line 44, columns 16-17:
  44 |   Proph.resolve(p, 0);
                       ^
  Type Error: This expression reads ghost state, so it can only be used inside a ghost block, spec, or ghost-typed field.
  [1]
