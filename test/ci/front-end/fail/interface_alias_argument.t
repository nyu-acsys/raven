  $ dune exec -- raven --shh ./interface_alias_argument.rav
  [Error] File "./interface_alias_argument.rav", line 17, columns 16-18:
  17 | module U = User[FB]
                       ^^
  Type Error: Module FB does not implement interface Echo[Int].
  [1]
