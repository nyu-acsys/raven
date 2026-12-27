  $ dune exec -- raven --shh ./parameter_named_as_interface.rav
  [Error] File "./parameter_named_as_interface.rav", line 15, columns 22-25:
  15 | module P = Pair[Good, Bad]
                             ^^^
  Type Error: Module Bad does not implement interface K.
  [1]
