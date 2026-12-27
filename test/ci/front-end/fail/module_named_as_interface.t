  $ dune exec -- raven --shh ./module_named_as_interface.rav
  [Error] File "./module_named_as_interface.rav", line 6, columns 9-12:
  6 |   module Lib : Lib { }
               ^^^
  Type Error: Module Lib must be declared as an interface. The function c is still abstract.
  [Error] File "./module_named_as_interface.rav", line 9, columns 16-22:
  9 | module Itself : Itself { }
                      ^^^^^^
  Error: Unknown identifier Itself.
  [Error] File "./module_named_as_interface.rav", line 12, columns 13-22:
  12 |   module X : Enclosing { }
                    ^^^^^^^^^
  Error: Unknown identifier Enclosing.
  [1]
