The phase-based proof keeps the original barrier code and contracts.

  $ dune exec -- raven --shh ./barrier_simplified.rav
  Verification successful.

Reuse the existing client against the same barrier and token contracts.

  $ sed 's/"barrier.rav"/"barrier_simplified.rav"/' barrier_client.rav > barrier_simplified_client.rav
  $ dune exec -- raven --shh --only BarrierClient ./barrier_simplified_client.rav
  Verification successful.

A synchronization cannot duplicate the token it returns.

  $ sed '/^  proc sync_up(/,/^  }/s/ensures Tk2.token(r)/ensures Tk2.token(r) \&\& Tk2.token(r)/' barrier_simplified.rav > duplicate_token.rav
  $ dune exec -- raven --shh --only Barrier.sync_up ./duplicate_token.rav > duplicate_token.out 2>&1
  [1]
  $ grep -q 'Verification Error:' duplicate_token.out
  $ grep -qi timeout duplicate_token.out
  [1]
