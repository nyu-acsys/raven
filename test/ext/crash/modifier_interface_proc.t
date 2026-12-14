  $ dune exec -- raven --shh --extension crash ./modifier_interface_proc.rav
  [Error] File "./modifier_interface_proc.rav", line 16, columns 7-14:
  16 |   proc recover()
              ^^^^^^^
  Type Error: Procedure recover has other modifiers than interface Recoverable declares for it.
  [1]
