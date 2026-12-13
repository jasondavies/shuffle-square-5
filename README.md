# Shuffle Squares Are 5-Avoidable

Jason Davies · [Hexagon 2612.01822](https://hexagonmath.org/2612.01822) · 13 December 2026

[Paper (PDF)](paper/shuffle-square-5.pdf) · [LaTeX source](paper/shuffle-square-5.tex) · [Lean theorems](ShuffleSquare.lean) · [Verification record](code/five-checks.json)

A **shuffle square** is a nonempty word whose positions split into two equal
subsequences. For instance, positions 1, 2, 4 and 3, 5, 6 in `010212` both
spell `012`. A word is free if none of its contiguous factors is a shuffle square.

**Result.** There are at least $3.537^n$ free words of every length $n$
on a fixed alphabet of five letters. There is also **one infinite free
word whose first $n$ letters can be generated deterministically in
polynomial time**. Its first 24 letters are

```text
010201030102012310340201
```

The proof uses elementary counting and a computer-assisted check of integer
inequalities. Lean 4 verifies the count, the certificate, both construction
rules and the polynomial bound on automaton vertices.

## Why it works

Each possible unfinished shuffle of a suffix has a queue of letters waiting
to be matched. Appending a letter can add it to the back of the queue or,
if it agrees with the front, remove that front letter. A new queue starts
at every position. An empty queue signals a completed shuffle.

Give each prefix a budget determined by a finite suffix automaton. Subtract
one charge per queue history to get the prefix's score. Completing a shuffle
costs the entire budget. Two inequalities ensure that, at a positive prefix,
the five child scores sum to at least $3.537$ times its score. Keeping only
positive children proves the count by induction and always leaves a possible
next letter. A scale factor for the full queue lets a finite table bound the
charges at **every** queue length.

### Two deterministic rules

* The [direct rule](code/prefix.py) keeps a count for each exact queue.
  It is simple and uses potentially exponential storage. The first 48
  letters are `010201030102012310340103010201030401031201210213`.
* The [polynomial rule](code/polynomial.py) exploits a strict gap. New
  histories leave a growth factor of 3.537, while an old queue's total
  charge grows by at most a factor of 3.535 across all five children.
  The ratio pays for periodically replacing queues by all words with the
  same profile. Weighted acyclic automata count the resulting histories.
  The polynomial degree bound is large. Start with a short prefix.

Both rules choose the least letter of positive score. They use different
scores and need no lookahead or random bits. See [the implementation
notes](code/README.md) and Sections 5–6 of the paper.

### Free words by index

[Corollary 5](paper/shuffle-square-5.pdf) makes the count constructive.
At length $n$, [indexed.py](code/indexed.py) generates a distinct free
word for each index from zero through $\lceil 3.537^n\rceil-1$ and
recovers the index in polynomial time. Index zero gives the prefix
of the polynomial rule. These examples use the table built by `make check`.

```sh
python3 code/indexed.py size 12                # 3833723
python3 code/indexed.py encode 12 1000000      # 120412141310
python3 code/indexed.py decode 120412141310    # 1000000
```

## Reproduce the result

A C++17 compiler and Python 3.9 or newer suffice for the independent check.
Run this command from the repository root. It uses a temporary directory
and prints a JSON report.

```sh
python3 code/reproduce_five.py
```

With GNU Make, the following targets keep generated data in `build/`.

| Command | Effect |
| --- | --- |
| `make check` | Recreate the weights, verify all rows, reject seven corruptions and compare with the recorded run. |
| `make example N=32` | Generate 32 letters by the direct rule. |
| `make polynomial N=14` | Generate 14 letters by the polynomial rule. |
| `make test` | Regenerate both examples, check every factor by direct partitions and compare automaton counts with literal histories. |
| `make paper` | Build the PDF with `latexmk` and pdfLaTeX. |
| `make lean` | Build the formal proof and audit its axiom dependencies. |
| `make all` | Run the checks, tests, paper build and Lean build. |

### Formal proof

Use [elan](https://github.com/leanprover/elan) with the pinned Lean and
Mathlib versions. On a fresh checkout, fetch the compiled Mathlib modules
before the first build.

```sh
lake exe cache get
make lean
```

The main theorems are [`ShuffleSquare.count_lower_bound` and
`ShuffleSquare.five_avoidable`](ShuffleSquare.lean). Their statements use
[order-preserving interleavings and contiguous factors](ShuffleSquare/Words.lean).
The theorem `ShuffleSquare.primitive_avoidable` proves that the letter
at index $n$ of the direct word is a primitive recursive function of $n$.
The theorem `ShuffleSquare.generation_rule` proves that the modified score
with 1,500 phases also gives an infinite free word.

The theorem `ShuffleSquare.automaton_rule` verifies the same conclusion
when the score is evaluated by the [automaton recurrence](ShuffleSquare/Automata/README.md).
The theorem `ShuffleSquare.automata_size` bounds each row by
$C(n+1)^{3000}$ vertices. Lean also verifies integer scaling and a linear
bit bound for the scaled mass of a row. Section 6 gives the full running-time
argument on paper. The theorem `ShuffleSquare.indexed_words` verifies the
length, avoidance and decoding identity for every index in range. The
Python and C++ source files are tested separately.

For a statement directly in terms of positions, see
[`ShuffleSquare.five_avoidable_positions`](ShuffleSquare.lean). In every
nonempty interval of the infinite word, color each position either true or
false. Reading each color in order always gives two different lists. This
statement uses just Lean and Mathlib definitions.

| Part of the proof | Lean files |
| --- | --- |
| Capture any shuffle-square suffix by a queue return | [Words](ShuffleSquare/Words.lean) |
| Positive scores, counting and infinite extension | [Potential](ShuffleSquare/Potential.lean), [Infinite](ShuffleSquare/Infinite.lean) |
| Primitive recursiveness of the direct construction | [Computable](ShuffleSquare/Computable.lean) |
| Descriptors for arbitrary queues and exact scale ratios | [View](ShuffleSquare/View.lean), [Scale](ShuffleSquare/Scale.lean) |
| Transfer the integer tests to arbitrary queues | [Table](ShuffleSquare/Table.lean), [Soundness](ShuffleSquare/Soundness.lean) |
| Check many inequalities at once and prove this sound | [Packed](ShuffleSquare/Packed/README.md) |
| Verify an actual table in the kernel | [Certificate](ShuffleSquare/Certificate.lean) |
| Growth with periodic replacements | [Reset](ShuffleSquare/Generations/Reset.lean), [Growth](ShuffleSquare/Generations/Growth.lean) |
| The original history retains enough mass across phases | [Product](ShuffleSquare/Generations/Product.lean), [Mean](ShuffleSquare/Generations/Mean.lean), [Safety](ShuffleSquare/Generations/Safety.lean) |
| Equivalence of the two descriptions of the modified score | [Cuts](ShuffleSquare/Automata/Cuts.lean), [Rows](ShuffleSquare/Automata/Rows.lean), [Evaluation](ShuffleSquare/Automata/Evaluation.lean) |
| Polynomial automata and exact arithmetic | [Size](ShuffleSquare/Automata/Size.lean), [Summaries](ShuffleSquare/Automata/Summaries.lean), [Arithmetic](ShuffleSquare/Automata/Arithmetic.lean), [Weight](ShuffleSquare/Automata/Weight.lean) |
| Capacities, encoding and decoding | [Index](ShuffleSquare/Index.lean) |

[Audit.lean](Audit.lean) prints the axioms and fails on any dependency outside
`propext`, `Classical.choice` and `Quot.sound`. The finite check uses
`decide +kernel`. The [reader](ReadRows.lean) supplies natural number literals.
Lean verifies the alphabet permutations, the initial maximum, and all the
inequalities. The proof works for **any** table that passes. It requires no
assumption about the C++ or Python programs, the enumeration of patterns, or
convergence of the search.

The first proof build can take several minutes. It recreates all data locally.
An optional second pass replays the compiled project declarations in the
Lean kernel. Use one worker to limit peak memory.

```sh
LEAN_NUM_THREADS=1 lake env leanchecker -v ShuffleSquare ReadRows
```

### Certificate data

[short_table.py](code/short_table.py) generates a transition table and
[make_certificate.cpp](code/make_certificate.cpp) computes integer weights.
The [standalone C++ verifier](code/verify_five.cpp) reconstructs its own
transitions from all balanced interleavings. Its only input is the weight
file. The [Lean input encoder](code/pack.py) supplies both transitions and
weights to the kernel check. The C++ report gives the row counts and slacks.

| Test | Nonsink rows | Minimum slack |
| --- | ---: | ---: |
| State inequality (4) | 1,394 | 49,343,297 |
| Queue inequality (5) | 11,542,320 | 506,542 |

The file `build/proof.bin` has 46,174,856 bytes. Each cell is an unsigned
32-bit integer in little-endian order. First come the 1,394 budgets in
lexicographic order of normalized states, empty state first. The remaining
cells are ordered by capped height, state and lexicographic descriptor
letters. The zero sink is implicit. The reproducible SHA-256 is recorded in
[the run report](code/five-checks.json). To check a separately supplied table,
run `build/verify_five path/to/proof.bin` after `make build/verify_five`.
