  $ dune exec -- raven --shh ./return_open_au.rav
  [Error] File "./return_open_au.rav", line 21, columns 12-13:
  21 |     return 0;
                   ^
  Verification Error: Missing commitAU or abortAU for open atomic update phi.
  [Error] File "./return_open_au.rav", line 16, columns 2-35:
  16 |   ghost var a0: Int := openAU(phi);
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: phi was opened here.
  [1]
