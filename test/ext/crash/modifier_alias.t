  $ dune exec -- raven --shh --extension crash ./modifier_alias.rav
  [Error] File "./modifier_alias.rav", line 4, columns 2-32:
  4 |   durable field alias = volatile
        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: Field alias is declared durable, but Alias.volatile is not.
  [1]
