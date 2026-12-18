# Well-Founded Orders

*Assumes: {{ref sec:termination-measure}} and the interfaces and modules from Part 3.*

Raven provides termination orders for common measures. This appendix explains how those
orders are represented and how to define one for a new type.

## Ackermann's lexicographic measure {#sec:ackermann-termination}

{{ref sec:termination-measure}} introduced a pair of integer counters. Ackermann's function,
in [`termination.rav`](./termination.rav), uses the same ordering with nested recursion:

```raven
func ackermann(m: Int, n: Int) returns (r: Int)
  decreases m, n
{
  m <= 0 ?
    n + 1 :
    (n <= 0 ? ackermann(m - 1, 1) : ackermann(m - 1, ackermann(m, n - 1)))
}
```

The inner call, `ackermann(m, n - 1)`, keeps `m` unchanged and decreases `n`. The outer call,
`ackermann(m - 1, ...)`, decreases `m`, regardless of the inner call's result. That result can
make the second component larger, so decreasing `n` alone would not justify every call.

[`broken/ackermann_single_measure.rav`](./broken/ackermann_single_measure.rav) uses just
`decreases m`. Raven rejects it with `This decreases clause's termination measure may not
decrease on this recursive call`: the inner call leaves `m` unchanged. The pair `m, n`
accounts for both kinds of descent.

## Defining a custom order {#sec:well-founded-order}

How did Raven know what “smaller” meant for `m` and `n`? It looked at their types.
Both are integers, so Raven used `Library.IntOrder`. A new value `x` counts as smaller
than the old value `y` if `0 <= x && x < y`. The lower bound matters. Without it, a
function could keep subtracting one forever.

An order is *well-founded* if you can't keep taking smaller and smaller steps forever.
That's exactly what we need for a termination measure. For a finite set, for example,
taking a proper subset always leaves you with fewer elements. So you can write
`decreases s` for a `FinSet[E]` and let Raven use `Library.SetOrder[E]`. You only have
to show that the new set is a proper subset of the old one. The library takes care
of the argument about the number of elements.

What if you want to use a type of your own? Suppose a procedure has just two states,
“still working” and “done”. It can call itself once to finish the job:

```raven
proc countDown(done: BoolOrder.T)
  decreases done
{
  if (!done.BoolOrder.unwrap) {
    countDown(BoolOrder.wrap(true))
  }
}
```

Here `BoolOrder.wrap(false)` means “still working” and `BoolOrder.wrap(true)` means
“done”. We want Raven to accept the step from `false` to `true`. So in our order
`true` has to count as *smaller* than `false`.

We could write a function `lt(x, y)` that tells Raven when `x` is smaller than `y`.
But what stops us from defining it to return `true` for every pair of values?
That would let us claim that a recursive call with exactly the same arguments
makes progress.

Raven asks us to justify our choice of `lt` by implementing an ordinary library
interface:

```raven
interface WellFoundedOrder : Type {
  val shape: Shape.T
  func lt(x: T, y: T) returns (res: Bool)
  func embed(x: T) returns (res: OrdinalBase.T)

  axiom lt_embed_mono()
    ensures forall x: T, y: T :: {lt(x, y)} lt(x, y) ==> Shape.less(shape, embed(x), embed(y))
}
```

The function `embed` assigns each value a *rank*. For our two states, think of the
rank as the number of recursive calls left. Give “still working” rank one and “done”
rank zero.

Why does the interface use `OrdinalBase.T` for ranks? Sometimes we need more room
than the natural numbers give us. Think back to Ackermann's function. Once the
first counter drops, the second can be as large as you like. We'd like a rank
for the pair `(1, 0)` that is larger than the ranks of *all* the pairs `(0, n)`
with `n >= 0`. If we give each `(0, n)` rank `n`, no natural number will do.

*Ordinals* extend the natural numbers with just this possibility. The first
infinite ordinal, written ω, is larger than every natural number. Yet there's
still no infinite descent. If you step down from ω, you have to pick some finite
number. However large you pick, you can only count down from there finitely
many times.

This is the trusted base for Raven's user-defined orders. The library represents
ordinal ranks as trees of type `Library.OrdinalBase.T`. Raven trusts the comparison
`Library.OrdinalBase.lt` to be well-founded. It includes extra checks because the
datatype lets you build trees that aren't in the usual form for writing ordinals.
For a single rank, as in our two-state example, choose `Library.Shape.leaf`.
The library can also combine ranks into pairs and compare them in the same
order as Ackermann's two counters.

This is the `axiom` pattern from {{ref sec:lemmas-and-axioms}} once again. When we
implement the interface, we have to prove `lt_embed_mono`. Whenever `lt(x, y)` holds,
the rank of `x` must be smaller than the rank of `y`. That rules out our always-true
definition. It would require a rank to be smaller than itself! More generally,
an infinite sequence of recursive calls would give us an infinite sequence of
decreasing ranks. That's why it suffices to prove this one implication.

Here's the implementation from [`well_founded_order.rav`](./well_founded_order.rav).
The long `OrdinalBase.cons` expression is how the library writes rank one.

```raven
module BoolOrder : Library.WellFoundedOrder {
  val shape: Library.Shape.T = Library.Shape.leaf

  rep type T = data {
    case wrap(unwrap: Bool)
  }

  func lt(x: T, y: T) returns (res: Bool) {
    x.unwrap && !y.unwrap
  }

  func embed(x: T) returns (res: Library.OrdinalBase.T) {
    x.unwrap ?
      Library.OrdinalBase.zero :
      Library.OrdinalBase.cons(Library.OrdinalBase.zero, 1, Library.OrdinalBase.zero)
  }

  lemma lt_embed_mono()
    ensures forall x: T, y: T :: {lt(x, y)} lt(x, y) ==> Library.Shape.less(shape, embed(x), embed(y))
  {
  }
}
```

There is only one case in which `lt(x, y)` holds. In that case `x` wraps `true` and
`y` wraps `false`, so Raven just has to check that zero is smaller than one. It can
do that automatically, which is why the lemma body is empty.

One detail is easy to miss and can cost real debugging time. `rep type T` is defined as a
one-case wrapper around `Bool`, not as `rep type T = Bool` directly. A `rep type` alias to a type
from *outside* the module resolves transparently to that other type's own identity once
elaborated. So a bare alias here would make a `decreases` clause of this type quietly resolve to
plain `Bool` (which has no `WellFoundedOrder` instance at all) rather than to `BoolOrder`.
`Library.Ordinal`, in the standard library itself, wraps `Library.OrdinalBase.T` for the same
reason.

### Other orders you can use

Before writing your own order, check whether one of the built-in options fits:

- For a recursive datatype, you can often use the value itself. For example, a
  nonempty list's tail counts as smaller than the list. Raven supplies this
  *structural* order for a self-recursive datatype without an explicit order.
- To combine two orders, use `Library.LexOrder[A, B]`. It compares the first
  components using `A`. If they are equal, it compares the second components
  using `B`. This is the same idea as in the Ackermann example. The library
  combines the two shapes for you with `Library.Shape.pair(A.shape, B.shape)`.
- `Library.MultisetOrder` lets you replace one number by several smaller ones.
  For example, replacing a single 5 by two copies of 2 makes the multiset
  smaller even though it now contains more elements. Negative entries are
  ignored and zero counts as an element.
- `Library.Ordinal` lets you use the library's ranks directly as measures.

See `lib/ext/decreasesExt/well_founded_order.rav` for the definitions and the
lemmas you can use with each order.

## Termination of ghost code {#sec:ghost-termination}

{{ref sec:ghost-blocks-erasure}} explains the type checks that prevent ghost code from changing
non-ghost state or control flow. Those checks do not establish termination. For recursive
`func`s and `lemma`s, Raven assumes termination unless a `decreases` clause asks it to check a
measure. An unfounded assumption can invalidate a proof, even when the ghost-state rules hold.

[`ghost_termination_gap.rav`](./ghost_termination_gap.rav) is a complete example that verifies
under this assumption:

```raven
lemma loopForever(n: Int)
  ensures false
{
  loopForever(n)
}

proc demo()
{
  {!
    loopForever(0)
  !}
  assert false
}
```

The recursive call assumes `loopForever`'s postcondition, so its body can establish `false`.
Calling the lemma then lets `demo` establish `false` as well. No non-ghost state is touched;
the missing justification is that this recursive proof terminates.

Adding `decreases n` makes Raven check that justification. It rejects the recursive call with
`This decreases clause's termination measure may not decrease on this recursive call`, because
`n` is unchanged. Give every recursive `func` or `lemma` a checked measure, including those
used only in ghost code.

To locate unchecked recursive functions and lemmas, use {{ref sec:strict-mode}}. It warns about
missing termination measures; supplying a `decreases` clause requests the actual check.

## Structural predicate measures {#sec:predicate-termination-measure}

A procedure or lemma can also use a predicate chunk from its precondition as its measure:

```raven
field next: Ref

pred lseg(x: Ref, y: Ref) {
  x == y ? true :
  (exists xnext: Ref :: own(x.next, xnext, 1.0) && lseg(xnext, y))
}

lemma append_tail(x: Ref, y: Ref, z: Ref)
  requires lseg(x, y) && own(y.next, z, 1.0)
  ensures lseg(x, z)
  decreases lseg(x, y)
```

When `x != y`, unfolding `lseg(x, y)` exposes the recursive chunk `lseg(xnext, y)`.
Full ownership of `x.next` determines `xnext`. A recursive call
using that child follows the predicate's inductive structure. Raven tracks descendants
through several unfolds and captures their arguments before subsequent assignments.
This uses least-fixpoint induction; it does not define an order on arbitrary `Perm` values.

The current support requires one concrete, non-inline predicate measure without output
parameters, appearing once as a top-level precondition chunk. Recursive arguments and
branch guards must be determined by parameters, equalities, or full field ownership.
Unrestricted existential choices and universally quantified resource chunks are not
supported. Raven conservatively discards descent information across calls, folds, inhales,
and exhales; at branch joins it retains only information available on both paths.
