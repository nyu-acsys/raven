  $ dune exec -- raven --shh ./unfold_func.rav
  [Error] File "./unfold_func.rav", line 10, columns 2-16:
  10 |   unfold M.f(0);
         ^^^^^^^^^^^^^^
  Type Error: Cannot unfold abstract function M.f.
  [Error] File "./unfold_func.rav", line 16, columns 2-22:
  16 |   unfold g(0)[y := x];
         ^^^^^^^^^^^^^^^^^^^^
  Type Error: A function unfold cannot bind witnesses.
  [Error] File "./unfold_func.rav", line 20, columns 2-12:
  20 |   fold g(0);
         ^^^^^^^^^^
  Type Error: Expected predicate or invariant identifier, but found g.
  [1]
