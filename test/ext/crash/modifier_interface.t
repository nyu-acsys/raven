  $ dune exec -- raven --shh --extension crash ./modifier_interface.rav
  [Error] File "./modifier_interface.rav", line 12, columns 2-31:
  12 |   field content = Volatile.cell
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: Field content has other modifiers than interface Store declares for it.
  [1]
