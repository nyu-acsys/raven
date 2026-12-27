  $ dune exec -- raven --shh ./uncountable_cells_type.rav
  [Error] File "./uncountable_cells_type.rav", line 1, columns 25-39:
  1 | module C = Library.Cells[Map[Ref, Bool]]
                               ^^^^^^^^^^^^^^
  Type Error: `Set[Ref]` cannot be used here as a type argument: interface Library.Countable requires more than a representation type -- it also declares function `code`, which a bare type does not supply. Pass a module that implements Library.Countable instead of a type here.
  [1]
