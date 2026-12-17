  $ dune exec -- raven --shh ./reveal.rav
  [Error] File "./reveal.rav", line 10, columns 2-20:
  10 |   reveal Hidden.get;
         ^^^^^^^^^^^^^^^^^^
  Type Error: Cannot reveal abstract function Hidden.get.
  [Error] File "./reveal.rav", line 14, columns 2-16:
  14 |   reveal sealed;
         ^^^^^^^^^^^^^^
  Type Error: Expected a function to reveal.
  [Error] File "./reveal.rav", line 21, columns 9-19:
  21 |   reveal overloaded;
                ^^^^^^^^^^
  Type Error: Ambiguous function name overloaded (2 candidates).
  [1]
