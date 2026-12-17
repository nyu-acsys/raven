  $ dune exec -- raven --shh --extension eris ./ec_wrong_mean.rav
  [Error] File "./ec_wrong_mean.rav", line 4, columns 2-71:
  4 |   var n := EC.rand(4; ECFn: EC.error(0.25), \i :: (i < 3 ? 0.5 : 0.0));
        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: Expected error may exceed the supplied error credits.
  [Error] File "./ec_wrong_mean.rav", line 4, columns 2-71:
  4 |   var n := EC.rand(4; ECFn: EC.error(0.25), \i :: (i < 3 ? 0.5 : 0.0));
        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
