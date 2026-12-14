  $ dune exec -- raven --shh --extension crash ./durable_access.rav
  [Error] File "./durable_access.rav", line 11, columns 4-20:
  11 |     r := loc(a).blk;
           ^^^^^^^^^^^^^^^^
  Type Error: The durable field Disk.blk may only be accessed in a physically atomic step.
  [1]
