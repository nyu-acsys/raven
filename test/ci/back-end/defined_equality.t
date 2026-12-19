  $ dune exec -- raven --shh ./defined_equality.rav
  [Error] File "./defined_equality.rav", line 15, columns 9-9:
  15 |   func ==(a: T, b: T) returns (r: Bool) {
                ^
  Verification Error: The postcondition of == may not hold.
  [Error] File "./defined_equality.rav", line 15, columns 7-9:
  15 |   func ==(a: T, b: T) returns (r: Bool) {
              ^^
  Related Location: This assertion may not hold.
  [1]
