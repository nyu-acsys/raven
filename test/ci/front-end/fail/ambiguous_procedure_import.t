  $ dune exec -- raven --shh ./ambiguous_procedure_import.rav
  [Error] File "./ambiguous_procedure_import.rav", line 21, columns 4-9:
  21 |     write(1);
           ^^^^^
  Type Error: Ambiguous name write, imported as A.write and B.write; qualify it.
  [1]
