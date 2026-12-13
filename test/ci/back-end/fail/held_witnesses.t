  $ dune exec -- raven --shh ./held_witnesses.rav
  [Error] File "./held_witnesses.rav", line 23, columns 4-9:
  23 |     g(b);
           ^^^^^
  Verification Error: A precondition may not hold for this call.
  [Error] File "./held_witnesses.rav", line 16, columns 20-32:
  16 |     requires exists d: List[C.T], u: List[C.T] :: C.p(d, u, y) && u == List.nil
                           ^^^^^^^^^^^^
  Related Location: No witness could be computed for d, so the value of the instance held since line 22 was used.
  [Error] File "./held_witnesses.rav", line 16, columns 50-62:
  16 |     requires exists d: List[C.T], u: List[C.T] :: C.p(d, u, y) && u == List.nil
                                                         ^^^^^^^^^^^^
  Related Location: This predicate may not hold.
  [Error] File "./held_witnesses.rav", line 29, columns 4-9:
  29 |     g(b);
           ^^^^^
  Verification Error: A precondition may not hold for this call.
  [Error] File "./held_witnesses.rav", line 16, columns 20-32:
  16 |     requires exists d: List[C.T], u: List[C.T] :: C.p(d, u, y) && u == List.nil
                           ^^^^^^^^^^^^
  Related Location: No witness could be computed for d, so the value of the instance held since line 27 was used.
  [Error] File "./held_witnesses.rav", line 16, columns 50-62:
  16 |     requires exists d: List[C.T], u: List[C.T] :: C.p(d, u, y) && u == List.nil
                                                         ^^^^^^^^^^^^
  Related Location: This predicate may not hold.
  [1]

  $ dune exec -- raven --shh --backend=symbolic ./held_witnesses.rav > symbolic.out 2>&1
  [1]
  $ grep -c '^Verification Error: A precondition may not hold for this call\.' symbolic.out
  2
