  $ dune exec -- raven --shh ./commit_au_results.rav
  [Error] File "./commit_au_results.rav", line 12, columns 2-25:
  12 |   commitAU(phi, old, ok);
         ^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: commitAU takes the 2 results of swap as one tuple, after the token and the procedure's arguments if given, as in commitAU(phi, (x, y)).
  [1]
