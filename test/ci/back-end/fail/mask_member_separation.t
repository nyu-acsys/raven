  $ dune exec -- raven --shh mask_member_separation.rav
  [Error] File "mask_member_separation.rav", line 40, columns 7-19:
  40 | module HoldingTouch = Holding[Touch]
              ^^^^^^^^^^^^
  Verification Error: Cannot establish invariant namespace separation between cell(y) and cell(e).
  [Error] File "mask_member_separation.rav", line 23, columns 4-14:
  23 |     C.call(e);
           ^^^^^^^^^^
  Related Location: This generic check requires the namespaces to be disjoint.
  [1]
