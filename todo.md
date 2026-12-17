17 dec, 2026:
- [ ] Keep trigger terms when splitting a quantified conjunction in a postcondition:
    `ensures forall x :: {t(x)} A(x) && B(x)` is checked as two quantifiers with the
    trigger `t(x)`, and the check of `B` alone lacks the term `t(x)`, so a fact the body
    proved with that trigger is not used (`owner_same` in
    `test/daisynfs/indirect_fs.rav` states the conjuncts separately).
- [ ] Bound the unfolding of recursive function definitions: the definitional axiom of
    a recursive `func` (e.g. `Pow.pow`, a former recursive `to_blkno`) triggers on every
    application and creates the application at the recursive argument, an unbounded
    matching loop that made unrelated checks time out. Limited functions (fuel) would
    fix it.
- [ ] Consider opaque functions (or a way to hide a definition outside of a scope):
    a large pure invariant in scope made crash checks time out; wrapping it in a pure
    predicate (`valid_tx`) works around it.
- [ ] Explain the failure of a `crash with` proof before a call whose callee has its
    own crash condition: the callee's crash variant consumes the resources first, so
    the proof's precondition fails, with no hint that the proof is unnecessary there.
- [ ] Keep the definitions of outer `ghost val`s inside loop bodies: loops become
    procedures, which lose a val's defining equation (e.g. `cur == inode_id(ino)`), so
    it must be repeated in the loop invariant, although vals never change.
- [ ] Parse a quantifier on the right of `==>` without parentheses: `ok ==> forall n ::
    ...` is a syntax error; `ok ==> (forall n :: ...)` is accepted.

13 dec, 2026:
- [x] Fix vacuous proofs with an unguarded quantified permission: after
    `requires forall a: Int :: own(loc(a).blk, d[a], 0.5)`, with `loc` a `free func`
    with an inverse, the VCG backend proves `assert false`; the symbolic backend does
    not, and a guard (`0 <= a ==> ...`) avoids it. Also when the quantifier is a
    predicate's body and the predicate is unfolded.
- [x] Prove the injectivity of an iterated separating conjunction indexed through a
    sequence, `forall k: Int :: 0 <= k && k < Seq.length(ds) ==> own(loc(ds[k]).f, ...)`,
    given `ds`'s distinctness: it fails even with the distinctness in the same clause.
- [x] Derive the agreement of two quantified fractional permissions on the same
    locations: `forall a :: a in s ==> own(c(a).f, m1[a], 0.5)` and
    `... own(c(a).f, m2[a], 0.5)` give `m1[a] == m2[a]` only with a per-element hint.
    Won't fix: explicit triggers such as `{m1[a]}` give it; no default triggers.
- [x] Compute witnesses for a map-valued existential over quantified field ownership,
    e.g. `exists r: Map[Int, Int] :: (forall i: Int :: 0 <= i && i < n ==>
    own(loc(i).f, r[i])) && ...`: no witness is found. Wrapping the quantified `own` in
    a predicate taking `r` works around it.
- [x] Lift map comprehensions in lowering, after witness computation, instead of in
    elaboration: witness computation could then drop `lifted_comprehension`, which
    recovers lifted comprehensions, and `entry_map` would build `{ k :: witness }`.
    Check what between elaboration and lowering relies on early lifting.
- [x] Compute witnesses when a body holds two instances of the same predicate that
    differ only in a constant argument (`slots(la, ra) && slots(lv, rv)`): neither
    `ra` nor `rv` is found, while two distinct predicates work. With constants it no
    longer fails; with reference arguments a held instance matching only under an
    aliasing condition took precedence over one matching exactly.
- [x] Report ambiguous bare names from wildcard imports: with `import Disk._` and
    `import Wal._` both declaring `write`, a call `write(v0, v1)` silently resolves to
    `Disk.write`.
- [x] Reject calls with more arguments than the callee has parameters: `p(10, 2)` of
    `proc p(x: Int)` is accepted, the extra argument dropped.
- [ ] Consider reporting ambiguous bare names of other symbols than procedures and
    lemmas from wildcard imports: the first import of a type, module or variable hides
    later ones. Types re-exported as `rep type T = A.T` must not count as ambiguous.
- [x] Improve the error for several results passed to `commitAU` without a tuple:
    `commitAU(phi, ok, txn)` reads `ok` as the procedure's arguments and reports a
    type mismatch; suggest `commitAU(phi, (ok, txn))`.
- [x] Repair or retire `test/concurrent/templates/give-up-simplified.rav`: it has no
    test; it type-checks now, but `traverse` and its callers fail verification.
    Repaired; it replaces `give-up.rav`.
- [x] Report an unknown operator as such: `<==>` gives "Ambiguous function name in
    (1 candidates)".
- [x] Unfolding an inline predicate gives a diagnostic labeled `[Warning]` whose text
    starts with "Error:"; make the two agree.
- [x] Consider allowing a bare `return` in a procedure with results, returning their
    current values; it is rejected ("found 0 return variable(s)").
- [x] Consider carrying a procedure's pure preconditions on parameters into loop
    invariants, or hinting at them when a loop invariant fails: loops become
    procedures, so such facts are lost unless restated.
- [x] Decide whether `assert forall ... with { ... }` should assume the quantifier's
    guard inside the `with` block; hints currently need an explicit `if`.

3 dec, 2026:
- [x] Show the failing part of a failed `assert`: other checks report the failing conjunct
    of the asserted expression, or of an inline predicate it applies, as a related
    location, but `assert` reports only the statement.

24 nov, 2026:
- [x] Add checked invariant-dependency bounds for opaque predicates, including an
    empty bound for sealed execution contexts, so fresh-region grants need no
    broad caller mask and private context representations can remain hidden.
- [x] Recognize specialized functor conformance when passing an opaque `F[X]`
    instance to a parameter constrained by a named interface alias `I[X]`, where
    `F[A] :> I[A]`. Passing the functor itself to an `I` parameter works.
    A transparent `module FI = F[Int]` passed to `module User[M: IntEcho]`, with
    `interface IntEcho = Echo[Int]` and `module F[A] : Echo[A]`, is rejected as well
    ("does not implement interface Echo[Int]").

18 nov, 2026:
- [ ] Investigate a symbol-resolution cache result that differs from an uncached
    lookup in `test/ci/front-end/merge_inherited_members.rav`: `K`, both an
    interface and a functor parameter (`module P[K: K]`), resolves differently
    when looked up through `scope_cache`. The test passes; check whether the cache
    can return a stale result here and whether some other program observes it.

10 nov, 2026:
- [x] Handle explicit quantifier triggers that become invalid after expanding inline
    functions: conditionals and Boolean connectives are rejected as SMT patterns,
    and an inline wrapper can erase a quantified variable from a multi-pattern.

1 nov, 2026:
- [ ] Audit extension-type identity: core type comparison and canonical type keys omit
    extension payloads such as ProphId's one-shot flag; generated adapter reuse
    currently skips extension types.

26 oct, 2026:
- [x] Resolve invariant aliases in required, granted, and explicit masks after
    generic module substitution, preserving argument prefixes and fresh identities.
- [x] Infer and freeze symbolic invariant namespace contracts and separation requirements
    at module boundaries; validate realizations compositionally, including higher-order
    functors. Reproductions are retained in `test/ci/back-end/pending-invariant-namespaces`.
- [x] Support invariant-carrying abstract predicates without hiding mask requirements.

25 oct, 2026:
- [ ] Requalify interface-defined helper lemmas' atomic token types when inheriting
    them into implementations: a helper taking `AtomicToken<operation>` currently
    mixes the interface's operation identity with the implementation's operation.
- [ ] Compact generated SMT symbol names while preserving canonical module
    identities and source diagnostics; measure SMT size, generation cost, and
    solver performance across seeds.
- [ ] Investigate cheaper canonical functor-instance lookup, including structured
    cache keys; profile before changing it, since its measured cost is small.
- [ ] Assess direct Z3 API integration to reduce SMT text generation, parsing,
    and transport costs; compare end-to-end performance and account for solver
    lifecycle, diagnostics, and reproducible query dumps.
- [x] Freshen initialized bind destinations before assuming the bind predicate:
    `ghost var x: Int := 0; x :| x == 7; assert x == 0;` verifies vacuously.
    Check existence before havocking the destinations and assuming the predicate;
    cover rebinding with non-vacuity regressions.

24 oct, 2026:
- [x] Share the generic instances introduced by implemented interfaces when
    creating implicit module instances, as explicit instances already do:
    `Library.Seq.of_list(xs)` now accepts `xs: Library.List[Int]`.
- [x] Infer nested generic arguments when selecting overloaded functions:
    `F.get(b)` for `b: Box[Int]` fails with "No applicable overload" when
    `F[E]` declares both `get(b: Box[E])` and `get(b: Bool)`. This also affects
    unsealed functors; single-function inference handles the nested argument.
- [x] Place generated instances with mixed global and functor-local arguments in
    a scope where all arguments are visible: `Pair.first(e, true)` inside
    `Generic[E]`, with `e: E`, creates `Pair[E, Bool]` outside `Generic` and
    fails with "Unknown identifier Generic.E". This also affects unsealed functors.
- [x] Allow applying a nested functor through an instantiated outer module:
    `module OuterInt = Outer[Int]` followed by
    `module InnerBool = OuterInt.Inner[Bool]` reports "expects 0 arguments"
    even though `Outer[E]` declares `module Inner[F: Library.Type]`.
- [x] Match doubly nested generic types across sealed signatures:
    `get(b: Box[Box[E]])` in a sealed implementation fails to match the same
    declaration in its interface before any client call is checked.
- [x] Construct values of nested type aliases in generic instances without
    spurious nominal mismatches: with `Rose[E]` declaring `type Forest = List[T]`
    and `type NestedForest = List[Forest]`, assigning
    `List.::(forest, List.nil)` to `IntRose.NestedForest` reports two incompatible
    types both printed as `List[List[Rose.T]]`. Passing an existing value of the
    alias to a function works; investigate constructor instantiation inference.

23 oct, 2026:
- [x] Make inhale/exhale fusion insensitive to contract conjunction grouping:
    normalize conjunctive assertions before matching resource transfers, preserving
    order, guards, source locations, and diagnostics. A fractional read with
    `requires own(x.contents, v, q) && q > 0.0` and
    `ensures own(x.contents, v, q) && r == v` currently fails to fuse, while
    separate clauses with adjacent ownership transfers fuse. Add a regression
    covering both forms; consider dependency-safe fusion across intervening pure
    assertions separately.
- [x] Update the tutorial discussion of atomic operations and the Atomics library
    to use `atomic proc`.

21 oct, 2026:
- [x] The printer emits a fold, unfold, openInv or closeInv without witnesses
    with an empty witness list and trailing spaces, as `fold lseg(c, l)[]  ;`;
    it should print `fold lseg(c, l)`.
- [x] Expand generated aliases when emitting recursive datatype declarations:
    `type T = data { case node(v: Int, children: List[T]) }` refers to an alias
    introduced by instantiation. The datatypes are already grouped together;
    their fields must reference the datatype sorts before the aliases are declared.

20 oct, 2026:
- [ ] Infer implicit ghost arguments from invariants in the precondition: for
    `proc acquire(l: Ref, implicit ghost r: Ref) requires lock_inv(l, r)`, a
    caller holding `lock_inv(l, b)` gets an arbitrary `r` from `acquire(l)` and
    is told that the invariant is not in its mask; `acquire(l, b)` verifies.

17 oct, 2026:
- [x] Wire the VS Code plugin's `ravenServer.maxNumberOfProblems` into the protocol.
    The setting is unused so far, and its defaults disagree (100 in `package.json`,
    1000 in `server.ts`). Raven: honor an explicit `--max-errors` under `--lsp-mode`,
    which has no limit by default, and bump `lsp_protocol` to 4. Plugin: pass
    `--max-errors` from protocol 4 on, and show the "Stopped after N errors" note,
    which has no location.
- [ ] Recover from type errors per statement inside a callable body; a body stops at
    its first error.
- [x] Editor: report the verification status of each procedure and lemma (verified,
    failed, timed out) and show it in the plugin; add `--only <name>` and a "Verify
    this" code lens.
- [x] Editor: emit resolved symbols and their types for go to definition and hover
    with types; hovers should show which functor instance a name resolves to.
- [x] Editor: a document outline from the members, modules and named assertions that
    `--lsp-annotations` lists with their extents.
- [ ] Editor: inlay hints for what the verifier infers: implicit type arguments,
    masks, and whether a call is atomic.
- [x] Editor: show counterexamples for failed assertions from Z3's model, mapped back
    through lowering and SSA.
- [x] Counterexamples: show which branches the failing path took, e.g. as inlay hints
    at each `if` on the path.
- [x] Map literals with a default, such as `{1 := 5, else 4}`, as counterexamples show
    maps.
- [x] Incremental verification: re-check only members whose dependencies changed
    since the last run.
- [ ] Editor: a "Show elaborated program" command that opens the elaborated or
    lowered program read-only; needs a flag that prints it to stdout.
- [ ] Plugin: snippets for procedures, lemmas, loops with invariants, and module and
    interface skeletons.

15 oct, 2026:
- [x] Generative functor instances with type arguments: in `G[Int]`,
    `Seq[E]` does not match `Seq[Int]` (independent of interfaces).
- [x] Investigate expressing error messages only in source-level terms: type errors
    currently expose internally generated modules, e.g. `GI.GenInst$$Seq$$G_E_T.T`
    instead of `Seq[E]`/`Seq[Int]`, and `TypeMod$$...` rep modules.
- [x] Support `==` on `Seq`.
- [ ] Finish the limited-functions branch.
- [ ] Add explicit triggers to the remaining (~500) untriggered user quantifiers.
- [x] Investigate solver flakiness under parallel `dune runtest`
    (`dist_counter`, `ticket_lock_atomic*`, `amortised_hash`); consider a solver
    option `smt.arith.nl.delay=200`.
- [x] Consider moving from exception-based to monadic error handling; then move
    the global warning/annotation refs into the monad's state and remove the
    second `try ... with` in `ExprTyping.set_checked_type`.
- [x] Look up unqualified destructors in the receiver's data type: `l.hd` on
    `l: Library.List[E]` fails with "Unknown identifier hd" unless `hd` is in scope.
- [x] Infer a functor argument that occurs only inside another instance: with
    `G[E]` taking a `Box[E]`, `G.first(b)` for `b: Box[Int]` fails with
    "Cannot unify type Box[G.E] with type Box[Int]", while an explicit
    `module GI = G[Int]` works.
- [x] Applying a user-defined functor to one of its own instances, as in
    `Box[Box[Int]]`, fails with "Unknown identifier Box.TypeMod$$...". Inside a functor
    `G[E]`, `Box[Box[E]]` is then not shared by `G[Int]` with `Box[Box[Int]]`.
- [x] Don't record editor annotations for generated modules: hovering over `Seq[Int]`
    shows the inherited member `free val default: T` of the module that wraps `Int`.

30 jul, 2026:
- [x] Consider warning when an explicitly named import (`import M.x`) is
    hidden by a declaration of `x` in the importing module. Local declarations
    intentionally take precedence regardless of declaration order, hiding the
    entire imported overload group. Keep this behavior; exclude wildcard
    imports from the warning, since their shadowing is common and intentional.

16 nov, 2024:
- [x] fix ident sanitization bug identified by Lucas.
- [x] move statistics counting to after type-checking for greater accuracy.

22 oct, 2024:
- [x] fix bug with existenials occuring in other variables' skolem function
    + [x] rewrite the entire elim_a functionality.
    + [x] fix issue with order of adding vs typechecking of mutually dependent skolems
- [x] add another assertion for ISC that quantifies over the actual value, not just location
- [x] exhale order of clause witness computation bug

- [x] formalize masks
- [x] introduce fold existential witness notation

- [x] move injectivity check outside.
- [x] Share ISC inverse functions and injectivity lemmas across predicate fold/unfold expansions via the source-level ISC cache
- [x] sweep to add default triggers for every Quant
    + [x] fix missing triggers in all `Expr.mk_binder` calls

- [x] add forks
- [x] toy around with preds as macros



Type-checking:
  - [x] Ensure that return variables are not allowed in pre-conditions
  - [x] Check argument counts and types for `openAU` and `commitAU`
  - [x] Check that assertions have type `Perm` (including `Bool`) and ternary conditions have type `Bool`
  - [x] Ensure that return variables of functions are not used in the function body
  - [x] Forbid implicit predicate input parameters; implicit parameters must follow `;`
  - [x] Check that `bindAU` assigns to exactly one ghost token of the enclosing procedure's token type

- [x] Implement mask computation to check interface <-> module compatibility
- [x] Revamp witness computation code

- [x] Fix `return proc()` stmts
- [x] Allow parsing of `map[m1][m2]` expressions
    (Thomas did implement a fix for this, but needs review)

- [x] Remove obsolete built-in CAS/FAA/XCHG AST definitions and the commented CAS grammar
- [x] Correct the FPU arity diagnostic to describe both location and reference/field forms
- [x] Allow types to be used as modules implementing Library.Type



===

- [x] Fix dependency analysis wrt auto lemmas
- [x] Investigate spurious "unknown"s in the middle of log files
