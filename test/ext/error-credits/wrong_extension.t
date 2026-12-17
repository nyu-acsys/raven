  $ dune exec -- raven --shh ./amortised_hash.rav
  [Error] File "./amortised_hash.rav", line 148, columns 6-31:
  148 |       EC.error(amortized_error)
              ^^^^^^^^^^^^^^^^^^^^^^^^^
  Error: this expression belongs to the eris extension; re-run with --extension eris.
  [Error] File "./amortised_hash.rav", line 234, columns 22-77:
  234 |     hashfun(x, mp) && EC.error(potential(max_hash_size, len(mp), val_size+1))
                              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Error: this expression belongs to the eris extension; re-run with --extension eris.
  [Error] File "./amortised_hash.rav", line 282, columns 13-38:
  282 |     requires EC.error(amortized_error)
                     ^^^^^^^^^^^^^^^^^^^^^^^^^
  Error: this expression belongs to the eris extension; re-run with --extension eris.
  [Error] File "./amortised_hash.rav", line 292, columns 9-34:
  292 |       && EC.error(amortized_error)
                 ^^^^^^^^^^^^^^^^^^^^^^^^^
  Error: this expression belongs to the eris extension; re-run with --extension eris.
  [1]
