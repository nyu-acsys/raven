  $ dune exec -- raven --shh mask_member_redefined.rav
  [Error] File "mask_member_redefined.rav", line 9, columns 2-37:
  9 |   mask footprint(e: Ref) { other(e) }
        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: Mask member footprint was already defined in interface Callback.
  [1]
  $ dune exec -- raven --shh mask_member_redeclared.rav
  [Error] File "mask_member_redeclared.rav", line 8, columns 2-24:
  8 |   mask footprint(e: Ref)
        ^^^^^^^^^^^^^^^^^^^^^^
  Type Error: Mask member footprint cannot be redeclared without a definition. It was already defined in interface Callback.
  [1]
  $ dune exec -- raven --shh mask_member_assertion.rav
  [Error] File "mask_member_assertion.rav", line 5, columns 13-17:
  5 |     requires m(x)
                   ^^^^
  Type Error: Expected a variable, field, or callable identifier, but found I.m.
  [1]
  $ dune exec -- raven --shh mask_member_arity.rav
  [Error] File "mask_member_arity.rav", line 5, columns 10-11:
  5 |     opens m(x, y)
                ^
  Type Error: Mask m takes 1 argument(s), but 2 are given here; write `_` for an argument left unspecified.
  [1]
  $ dune exec -- raven --shh mask_member_argument.rav
  [Error] File "mask_member_argument.rav", line 6, columns 24-30:
  6 |   mask m(x: Ref) { cell(x.next) }
                              ^^^^^^
  Type Error: The arguments of a mask entry are the parameters of the mask member, or trailing _.
  [1]
  $ dune exec -- raven --shh mask_member_type.rav
  [Error] File "mask_member_type.rav", line 5, columns 24-25:
  5 |   mask m(k: Int) { cell(k) }
                              ^
  Type Error: k has type Int, but cell expects Ref.
  [1]
