  $ dune exec -- raven --shh --extension crash ./durable_alloc.rav
  [Error] File "./durable_alloc.rav", line 9, columns 4-21:
  9 |     x := new(blk: 0);
          ^^^^^^^^^^^^^^^^^
  Type Error: A durable field such as Disk.blk cannot be allocated: durable locations are reached by address.
  [1]
