  $ dune exec -- raven --shh ./bind_au_in_loop.rav
  [Error] File "./bind_au_in_loop.rav", line 10, columns 4-47:
  10 |     ghost val t: AtomicToken<incr> := bindAU();
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: Expected procedure with atomic specification.
  [1]
