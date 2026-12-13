# The polynomial construction in Lean

The [main theorems](../../ShuffleSquare.lean) connect the modified score
in Section 5 of the [paper](../../paper/shuffle-square-5.pdf) to the
automata in Section 6. All files here use the namespace
`ShuffleSquare.Automata`.

## Two ways to compute the charge

In [Language](Language.lean) an automaton acts on a payoff function
$f$ by taking the sum of $A(x)f(x)$ over its words $x$. This is a
linear map, so we can add and scale automata. The lemma `Short.expand`
in [Support](Support.lean) recovers this formula from the coefficients
$A(x)$ whenever the language has bounded support.

For example, for input block `0102` and current generation `02`, a
complete transfer has two possibilities. The last letter must be popped.
Popping the first `0` yields `10` and popping the second yields `01`.
The transformation `finish` returns one copy of each.

* [Cuts](Cuts.lean) splits the histories by the **first** time the
  current generation is exhausted. The payoff `trail` counts paths with
  a nonempty unconsumed tail. All other paths use `finish` followed by a
  handoff to another generation.
* [Rows](Rows.lean) defines the languages at the start of each generation.
  For cut $t$ and phase $c$, `row w t c` is $K A_{t,c}$ in the paper's
  notation. The dummy cut zero has no starts.
* [Evaluation](Evaluation.lean) sums the full future charge over all
  cuts and phases in two ways. Splitting at the next promotion gives
  final charges plus transfers. Splitting by how the row was created
  gives starting charges plus the same transfers. Cancelling proves
  `evalScore_eq` for every word and potential.

## Why the graphs remain small

[Graph](Graph.lean) describes a finite directed acyclic graph. A vertex
has a rank and a language. Its terminal weight is the coefficient of the
empty word. Each letter leads to a nonnegative weighted sum of vertices
of lower rank. Theorem `split_vertex` recovers the original language
from these data. Lemma `Mix.weights` combines parallel edges.

| Operation | Bound or invariant | Proof |
| --- | --- | --- |
| Finish a block of length $m$ | At most $m$ new vertices per input vertex | [Layers](Layers.lean) |
| Group words by profile | Equal profiles are preserved by concatenation. There are at most $C(n+1)^2$ profiles. | [Profiles](Profiles.lean) |
| Replace all promoted words at phase zero | One vertex per profile suffices. | [ResetGraph](ResetGraph.lean) |
| Form a row at phase $c$ | At most $((C+3)(n+1)^2)^{c+1}$ vertices. Phases at or beyond $t-1$ are identical at cut $t$. | [Size](Size.lean) |
| Compute the remaining charges | Only a vertex and a pushed profile are needed at each position. | [Summaries](Summaries.lean) |

Here $C$ is the fixed number of queue descriptors, including the empty
descriptor. Since $c<1500$, the vertex bound is polynomial in $n$.

## Integer arithmetic

Put $D=5\cdot3535$ and $B=5\cdot3537$.
[Scaling](Scaling.lean) proves that multiplying `row w t c` by $D^t$
makes the resulting masses nonnegative integers. Each promoted letter
was pushed in the block that just ended. The factor of five from that
step pays for the division at a replacement.

[Weight](Weight.lean) proves that the sum of these integers is at most
$(4B)^t$. [Arithmetic](Arithmetic.lean) proves that
$KD^n4^n\widetilde P(w)$ is an integer, including the charges from the
unfinished generations.

## Scope

Lean verifies the mathematical recurrence, its equivalence to the
history rule, the existence of the bounded graphs, and these arithmetic
properties. The running-time argument is in the paper. The
[Python implementation](../../code/polynomial.py) is tested against
[explicit weighted histories](../../code/test_polynomial.py).
