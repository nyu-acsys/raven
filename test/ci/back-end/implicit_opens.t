A call's implicit argument that its callee's mask names is pinned to the one instance of
the caller's mask; an omitted implicit argument may be written _, as the elaborated
program prints it:

  $ dune exec -- raven --shh --verbosity=debug ./implicit_opens.rav 2> /dev/null | tail -1
  Verification successful.
  $ grep -E "^ +(touch|both)\(" front_end_output.log
         touch(x^1, m0^1);
         touch(x^1, m0^1);
         both(x^1, _, m0^1);
