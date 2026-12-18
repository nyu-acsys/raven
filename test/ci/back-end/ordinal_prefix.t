  $ dune exec -- raven --shh --strict ./ordinal_prefix.rav
  [Error] File "./ordinal_prefix.rav", line 23, columns 2-19:
  23 |   descent(initial);
         ^^^^^^^^^^^^^^^^^
  Verification Error: A precondition may not hold for this call.
  [Error] File "./ordinal_prefix.rav", line 9, columns 11-43:
  9 |   requires Library.Ordinal.lt(prefix(o), o)
                 ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
