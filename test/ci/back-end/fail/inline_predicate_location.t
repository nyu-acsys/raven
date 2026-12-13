  $ dune exec -- raven --shh inline_predicate_location.rav
  [Error] File "inline_predicate_location.rav", line 14, columns 1-1:
  14 | }
        ^
  Verification Error: A postcondition may not hold at this return point.
  [Error] File "inline_predicate_location.rav", line 12, columns 10-16:
  12 |   ensures one(x)
                 ^^^^^^
  Related Location: This application of inline predicate one may not hold.
  [Error] File "inline_predicate_location.rav", line 3, columns 2-8:
  3 |   x == 1
        ^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "inline_predicate_location.rav", line 17, columns 2-8:
  17 |   use(2)
         ^^^^^^
  Verification Error: A precondition may not hold for this call.
  [Error] File "inline_predicate_location.rav", line 7, columns 11-17:
  7 |   requires one(x)
                 ^^^^^^
  Related Location: This application of inline predicate one may not hold.
  [Error] File "inline_predicate_location.rav", line 3, columns 2-8:
  3 |   x == 1
        ^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "inline_predicate_location.rav", line 41, columns 2-11:
  41 |   W.work(2)
         ^^^^^^^^^
  Verification Error: A precondition may not hold for this call.
  [Error] File "inline_predicate_location.rav", line 27, columns 13-24:
  27 |     requires C.chosen(x)
                    ^^^^^^^^^^^
  Related Location: This application of inline predicate chosen may not hold.
  [Error] File "inline_predicate_location.rav", line 34, columns 4-10:
  34 |     x == 1
           ^^^^^^
  Related Location: This assertion may not hold.
  [1]
