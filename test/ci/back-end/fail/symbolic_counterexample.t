A model coalesces aliases.

  $ dune exec -- raven --shh --backend=symbolic --counterexamples --only=fixed ./counterexample.rav > fixed.log 2>&1
  [1]
  $ grep -E '^  (r = Ref#1|s = Ref#1|Ref#1\.f = 4 \(permission 1\))' fixed.log
    r = Ref#1
    s = Ref#1
    Ref#1.f = 4 (permission 1)

Quantified ownership is sampled at the reference locals.

  $ dune exec -- raven --shh --backend=symbolic --counterexamples --only=sampled ./symbolic_counterexample.rav > sampled.log 2>&1
  [1]
  $ grep -E '^  (value = 4|Ref#[12]\.f = 4 \(permission 1\))' sampled.log
    value = 4
    Ref#1.f = 4 (permission 1)
    Ref#2.f = 4 (permission 1)

The second conjunct sees the residue of the first, while the report shows the
statement-entry heap.

  $ dune exec -- raven --shh --backend=symbolic --counterexamples --only=overconsumed ./symbolic_counterexample.rav > overconsumed.log 2>&1
  [1]
  $ grep -E '^  (Heap at statement entry|Failing resource check|Ref#1\.f|available|requested)' overconsumed.log
    Heap at statement entry (model)
    Ref#1.f = 4 (permission 1)
    Failing resource check (model)
    available = nothing
    requested = own(r.f, 4)

A failing check shows the resources available and requested as own predicates, with
the permission of a fractional field unless it is full, and nothing for none.

  $ dune exec -- raven --shh --backend=symbolic --counterexamples --only=half ./symbolic_counterexample.rav 2>&1 | grep -E '^  (available|requested)'
    available = own(r.f, 4, 1/2)
    requested = own(r.f, 4)
  $ dune exec -- raven --shh --backend=symbolic --counterexamples --only=ghost_field ./symbolic_counterexample.rav 2>&1 | grep -E '^  (available|requested)'
    available = own(r.g, 3)
    requested = own(r.g, 5)
  $ dune exec -- raven --shh --backend=symbolic --counterexamples --only=ghost_elsewhere ./symbolic_counterexample.rav 2>&1 | grep -E '^  (available|requested)'
    available = nothing
    requested = own(s.g, 2)

Predicates and invariants are shown as their instances, with their outputs.

  $ dune exec -- raven --shh --backend=symbolic --counterexamples --only=spends_quantified ./atomic_call_abort_frame.rav > snapshot.log 2>&1
  [1]
  $ grep -E '^  cInv' snapshot.log
    cInv(Ref#1)
  $ dune exec -- raven --shh --backend=symbolic --counterexamples --only=predicate_value ./symbolic_counterexample.rav > predicate.log 2>&1
  [1]
  $ grep -E '^  (cell|available|requested)' predicate.log
    cell(Ref#1, 3)
    available = cell(r, 3)
    requested = cell(r, 4)
  $ dune exec -- raven --shh --backend=symbolic --counterexamples --only=predicate_elsewhere ./symbolic_counterexample.rav 2>&1 | grep -E '^  (available|requested)'
    available = nothing
    requested = cell(s, 3)

A joined heap shows the model's chosen chunk.

  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --counterexamples --only=joined ./symbolic_counterexample.rav > joined.log 2>&1
  [1]
  $ tr -d '\r' < joined.log | grep -Ec '^  Ref#1\.f = [56] \(permission 1\)$'
  1
  $ grep -Eo 'f = [56] |Branch: [a-z]+ at line 21' joined.log | awk '{print ($2 == "=" ? $3 : $2)}' | paste -sd' ' - | grep -Ecx '5 then|6 else'
  1

A counterexample shows the arm its path takes at each conditional: on a path of its own,
or one joined after the conditional or at a cut.

  $ dune exec -- raven --shh --backend=symbolic --counterexamples --only=branched ./symbolic_counterexample.rav 2>&1 | grep -F Branch
  [Error] Branch: then at line 50
  [Error] Branch: skipped at line 51
  $ dune exec -- raven --shh --backend=symbolic --symbolic-joins --counterexamples --only=branched_at_cut ./symbolic_counterexample.rav 2>&1 | grep -F Branch
  [Error] Branch: then at line 64
  [Error] Branch: else at line 65

The ordinary failure diagnostic has no counterexample information.

  $ dune exec -- raven --shh --backend=symbolic --only=overconsumed ./symbolic_counterexample.rav > ordinary.log 2>&1
  [1]
  $ grep -Ei 'counterexample:' ordinary.log
  [1]

No counterexample shows names of the encoding.

  $ cat *.log | grep -E '[$]|frac_|PredHeapRA|agree|count_|Symbolic heap'
  [1]
