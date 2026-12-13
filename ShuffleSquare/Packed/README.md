# How Lean checks the certificate

The target is [`Table.Valid`](../Table.lean), the exact integer conditions
in Section 3 of the [paper](../../paper/shuffle-square-5.pdf). It takes
only a transition table and a weight function. In particular, we do not
have to verify the method that found the weights.

There are two separate theorems.

* [`valid`](Sound.lean) proves that for **any** collection of rows, passing
  every test implies `Table.Valid`.
* [`exists_checked`](../Certificate.lean) supplies one such collection.
  The proof splits the 1,395 states, including the sink, into 256 intervals.
  Lean's kernel verifies each interval by reduction with `decide +kernel`.

The [main proof](../../ShuffleSquare.lean) combines these theorems
with the counting argument.

## Checking thousands of inequalities in one operation

A layer of weights is a single natural number. Each weight occupies a
base-$2^{44}$ digit, with the first entry in the least significant digit.
The checker takes the low 32 bits of each input digit as its value.
Shifting by a multiple of 44 bits and masking moves a particular part of
a layer into place.

For example, a two-letter queue $ab$ has index $5a+b$. After pushing $c$
and renaming by $p$, its new index is $25p(a)+5p(b)+p(c)$ in the
three-letter layer of the successor state. The operations in
[Select](Select.lean) and [Geometry](Geometry.lean) fetch all such
values at once, one per digit. [Transitions](Transitions.lean) proves
the index formulas for each of the six cases.

[Batch](Batch.lean) adds the five push costs and one pop cost. Each
left-hand digit is at most $1300(2^{32}-1)$ and each right-hand digit
is at most $707(2^{32}-1)$. [Arithmetic](Arithmetic.lean) proves that
addition and multiplication by these coefficients cannot carry between
digits.

For a digitwise comparison $X_i \le Y_i$, we compute a candidate
difference $D$ by subtraction and keep just 43 bits per digit. We then
check that $X+D=Y$ on the whole layer. Since
$1300(2^{32}-1)+(2^{43}-1)<2^{44}$, this addition also has no carries.
Equality therefore implies the desired inequality at every digit, even
if the initial subtraction borrowed across a digit boundary.
See [`fits_le`](Masks.lean).

For a long queue, popping may reveal letters that the descriptor omitted.
The encoder supplies a proposed upper bound on every possible new weight.
[`bound_pop`](Majorant.lean) proves that the checks cover all choices of
hidden letters. At capped height 12 this includes both possible new heights,
11 and 12.

## Data layout

[`code/pack.py`](../../code/pack.py) produces `build/packed.bin` from
`short.table` and `proof.bin`. [`ReadRows.lean`](../../ReadRows.lean) reads
the file during elaboration and builds a balanced tree of literals.
The kernel checks the resulting witness. There is no proof obligation to
trust the reader or to match a particular hash.

Each row consists of the ten little-endian fields in [`Row`](Check.lean).

| Field | Meaning | Bytes |
| --- | --- | ---: |
| `targets` | Five 11-bit state indices | 7 |
| `names` | Five permutations, each with five 3-bit images | 10 |
| `v` | Budget | 11 |
| `w₁` through `w₅` | One field for each exact height | 33, 143, 693, 3,443, 17,193 |
| `long` | Seven blocks of 625 weights for heights 6 to 12 | 24,068 |
| `upper` | Seven blocks of 125 pop bounds, each padded to 625 entries | 24,068 |

A pair of 44-bit digits uses eleven bytes. The last pair in each weight
field has a zero padding digit. There are 69,669 bytes per row and
97,188,255 bytes in the generated file. State 0 is the start. State
1,394 is the sink.
