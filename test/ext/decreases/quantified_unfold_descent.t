  $ dune exec -- raven --shh ./quantified_unfold_descent.rav
  [Error] File "./quantified_unfold_descent.rav", line 12, columns 12-19:
  12 |   decreases list(x)
                   ^^^^^^^
  Verification Error: This decreases clause's termination measure may not decrease on this recursive call.
  [1]
