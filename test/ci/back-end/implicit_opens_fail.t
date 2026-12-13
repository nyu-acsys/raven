A callee's mask naming an omitted implicit argument: two instances of the caller's mask
leave it undetermined, and the one instance it is pinned to must satisfy the callee's
precondition:

  $ dune exec -- raven --shh ./implicit_opens_fail.rav
  [Error] File "./implicit_opens_fail.rav", line 22, columns 2-11:
  22 |   touch(x);
         ^^^^^^^^^
  Verification Error: Cannot call touch. The invariant guard required by touch is not available in the current mask.
  [Error] File "./implicit_opens_fail.rav", line 31, columns 2-11:
  31 |   touch(x);
         ^^^^^^^^^
  Verification Error: A precondition may not hold for this call.
  [Error] File "./implicit_opens_fail.rav", line 8, columns 11-23:
  8 |   requires handle(x, m) && guard(m)
                 ^^^^^^^^^^^^
  Related Location: This predicate may not hold.
  [1]
