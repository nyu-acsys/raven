# Tests

```
dune build @quick -j2   # A representative subset, for iteration.
dune runtest -j2        # All tests; CI runs these.
```

`quick` selects existing test actions through the aliases in [test/dune](dune), so
Dune shares their results with `runtest`: running `quick` first repeats nothing.

The quick suite includes all tests of the larger case studies (`comparison`,
`concurrent`, `rec-preds`, `arrays`, `iterated-star`, `viper-seq`,
`generic_mod_inst`), the unit tests, and the tests of the library. From the focused
tests in `ci`, `ext` and the tutorial it takes those that together execute nearly
all of the verifier's code the full suite executes, plus expected verification
failures: the soundness regressions and a rejected program per feature and per
tutorial chapter.

Add a test to `quick` only when it executes code that `quick` does not already
cover, measured with coverage, or when it is a soundness regression; a new feature
needs a successful verification and a meaningful rejection there. Review the
selection by behavior rather than by a timing threshold.
