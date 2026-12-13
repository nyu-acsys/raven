  $ dune exec -- raven --shh --typeonly ./functor_member_no_result.rav
  [Error] File "./functor_member_no_result.rav", line 6, columns 22-22:
  6 |   module Lift[X: Elem]
                            ^
  Syntax Error: Module Lift has parameters but no body, so it must name the interface of its result.
  [1]

  $ dune exec -- raven --shh --typeonly ./functor_member_sealed.rav
  [Error] File "./functor_member_sealed.rav", line 6, columns 9-30:
  6 |   module Lift[X: Elem] :> Elem
               ^^^^^^^^^^^^^^^^^^^^^
  Syntax Error: Module Lift has no definition, so it cannot be sealed with ':>'.
  [1]

  $ dune exec -- raven --shh --typeonly ./functor_member_interface.rav
  [Error] File "./functor_member_interface.rav", line 6, columns 12-32:
  6 |   interface Lift[X: Elem] : Elem
                  ^^^^^^^^^^^^^^^^^^^^
  Syntax Error: Interface Lift has parameters, so it needs a body.
  [1]

  $ dune exec -- raven --shh --typeonly ./functor_member_in_module.rav
  [Error] File "./functor_member_in_module.rav", line 5, columns 7-12:
  5 | module Plain {
             ^^^^^
  Type Error: Module Plain must be declared as an interface. The module Lift is still abstract.
  [1]

  $ dune exec -- raven --shh --typeonly ./functor_member_top_level.rav
  [Error] File "./functor_member_top_level.rav", line 5, columns 7-11:
  5 | module Lift[X: Elem] : Elem
             ^^^^
  Type Error: The module Lift cannot be abstract here. An abstract member can only be declared in an interface.
  [1]

  $ dune exec -- raven --shh --typeonly ./functor_member_other_argument.rav
  [Error] File "./functor_member_other_argument.rav", line 18, columns 25-29:
  18 |   module Lift[X: Elem] : Over[IntElem] {
                                ^^^^
  Type Error: Module Lift implements interface Over with other arguments than interface Maker declares for it.
  [1]

  $ dune exec -- raven --shh --typeonly ./functor_member_parameter_count.rav
  [Error] File "./functor_member_parameter_count.rav", line 18, columns 9-13:
  18 |   module Lift[X: Elem, Y: Elem] : Over[X] {
                ^^^^
  Type Error: Module Lift must take one module parameter, as interface Maker declares.
  [1]

  $ dune exec -- raven --shh --typeonly ./functor_member_missing.rav
  [Error] File "./functor_member_missing.rav", line 17, columns 7-10:
  17 | module Bad : Maker {
              ^^^
  Type Error: Module Bad must be declared as an interface. The module Lift is still abstract.
  [1]

  $ dune exec -- raven --shh --typeonly ./functor_member_alias.rav
  [Error] File "./functor_member_alias.rav", line 22, columns 9-13:
  22 |   module Lift = MyLift
                ^^^^
  Type Error: Module Lift must implement interface signature of Lift according to interface Maker.
  [1]

