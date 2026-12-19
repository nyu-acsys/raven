  $ dune exec -- raven --shh ./equality_operator_contract.rav
  [Error] File "./equality_operator_contract.rav", line 5, columns 7-9:
  5 |   func ==(a: T, b: T) returns (r: Bool)
             ^^
  Type Error: The equality of a module's type T must be declared as `func ==(a: T, b: T) returns (r: Bool)`, without a contract: it is the solver's equality on T.
  [1]
