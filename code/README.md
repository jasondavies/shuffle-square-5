# Reproducing and constructing the words

Run commands from the [repository root](../README.md). No third-party
Python packages are required. Both programs compare exact integers.

```sh
make check
make polynomial N=14
make example N=32
make test
```

Both programs generate prefixes of fixed infinite words. The requested
length only determines when to stop. Neither program calls a shuffle-square
recognizer during generation.

## Which score is being computed?

[The direct rule](prefix.py) subtracts the charge for each queue history
from the budget of a prefix. It groups equal queues with their multiplicities.

[The polynomial rule](polynomial.py) additionally tracks a split between
generations and a phase. After all letters present at the start of a
generation have been popped, the letters pushed since then form the next
generation. For example, the path on `010212` that pushes positions 1, 2
and 4 has the following boundaries.

| Input read | Remaining current generation | Next generation being pushed |
| --- | --- | --- |
| 0 | 0 | empty |
| 01 | 0 | 1 |
| 010 | 1 | empty |
| 0102 | 1 | 2 |
| 01021 | 2 | empty |
| 010212 | empty | empty |

Each promotion advances the phase modulo 1,500. At phase zero the promoted
word is replaced by all words with its length, descriptor and number of
equal adjacent pairs. Each receives the old mass divided by $5^h$, where
$h$ is the exact length. This includes the original word. An empty queue is
charged once and never extended.

Without any compensation the original path could lose too much mass. Every
push or pop after the initial push therefore multiplies mass by
$3537/3535$. This is exactly the ratio allowed by the two certificate
inequalities. Lemma 4 in the [manuscript](../paper/shuffle-square-5.pdf)
shows why averaging the phases pays for all replacements.

## Reading the implementation

* `join` computes the profile of a concatenation. Only one new adjacent
  pair can cross the join.
* `Node` stores a terminal weight and labelled edges to smaller acyclic
  automata. `linear` forms weighted sums by merging root choices.
  `summaries` follows paths forward, combining those at the same vertex
  with the same profile. Later calls reuse the totals at the requested root.
* `finish` handles a block ending in the last pop of a generation. The
  one-letter base case forces that final pop. A longer block branches on
  assigning its first letter to a push or a pop. Each layer only needs
  vertices reached by the forward scan.
* `reset` builds paths for the allowed profiles. `predecessors` works
  backwards, omitting profiles from which no desired terminal is reachable.
  A path from the empty profile spells exactly one queue. Its terminal
  weight is the replacement mass for that queue.
* `scan` computes the profile totals of paths ending with a **nonempty**
  tail of the old generation. It records the vertices reached before
  each letter so that `finish` can work backwards from a final pop.
  The two results are disjoint.
* `extend` builds the row at the new cut. Earlier rows are shared by
  every candidate child. Slot $c$ at cut $t$ represents the automaton
  $A_{t,c}$ of Section 6. At most $t-1$ promotions can have occurred, so
  phases $c\ge t-1$ have identical rows. The code also compares the
  terminal weights and outgoing edges of adjacent final slots. If they
  coincide, `share_tail` merges them. Once every earlier block uses
  its final slot, every further positive phase is identical. `at`
  reads a shared slot and `copies` accounts for its multiplicity.
* `score` applies the suffix state and its current letter permutation
  to profile totals. The scaling factor is $K D^t 4^t$, with $K=1500$
  and $D=5\cdot3535$. The factor $4^t$ clears the denominators of queue
  charges. The other factors clear every division in the history weights.

The polynomial bound is asymptotic. The straightforward estimate in Section 6
already allows $O(n^{3000})$ vertices in a single automaton, although this
bound is loose. For experiments, start with short lengths. An invocation
like `python3 code/polynomial.py 24` gives `010201030102012310340201`.
The direct rule first differs at letter 22. A longer example from
`make polynomial N=32` is `01020103010201231034020102030102`.

## Tests

[test_polynomial.py](test_polynomial.py) compares the automata with a literal
simulation that enumerates every replacement. It checks the entire
word-to-mass map at every cut and phase as well as the final profile totals.
The tests exercise all 243 ternary words of length five with one, two and
three phases, as well as examples that reveal hidden letters in long queues.
These small phase counts test the recurrence.
Only the full phase count is used by the construction. The tests also check
the score inequality, the least-letter choice and the mass of true completions.

[test_prefix.py](test_prefix.py) checks suffix returns against partitions
on all ternary words through length seven. The two displayed prefixes are
regenerated, and every nonempty contiguous factor is checked by assigning
its positions to the two copies in all compatible ways.
