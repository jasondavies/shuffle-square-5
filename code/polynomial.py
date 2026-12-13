"""Deterministic polynomial-time prefix construction from Sections 5 and 6.

This is a reference implementation. Its polynomial has very high degree.
For modest lengths the simpler exponential program prefix.py can be faster.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

from prefix import ALPHABET, BUILD, Certificate

K = 1500
# At cut t all history weights are scaled by K * D**t. A start has
# weight D**t in each phase. Advancing one letter multiplies by B.
D = 5 * 3535
B = 5 * 3537
assert B**(2*K) >= 5 * D**(2*K)

# A profile gives exact length, descriptor letters, and number of equal pairs.
EMPTY = (0, b"", 0)
SINGLE = [(1, bytes([a]), 0) for a in ALPHABET]


def join(p, q):
    """Profile of the concatenation, including the pair across the join."""
    if not p[0]:
        return q
    if not q[0]:
        return p
    h, x, e = p
    k, y, f = q
    z = x + y
    return (h+k, z if h+k <= 5 else z[:3] + z[-1:], e+f+(x[-1] == y[0]))


class Node:
    """Acyclic word automaton. Path weight includes the terminal weight."""
    __slots__ = ("end", "edges", "height")

    def __init__(self, end, edges=()):
        self.end = end
        self.edges = tuple(edges)  # triples (letter, destination, coefficient)
        self.height = max((v.height+1 for _, v, _ in self.edges), default=0)


ZERO = Node(0)
ONE = Node(1)


def linear(terms):
    """Sum weighted languages, merging only the outgoing edges at the root."""
    end = 0
    edges = Counter()
    for coeff, node in terms:
        end += coeff * node.end
        for a, v, weight in node.edges:
            edges[a, v] += coeff * weight
    if not edges and end == 0:
        return ZERO
    return Node(end, ((a, v, c) for (a, v), c in edges.items()))


def vertices(root):
    """Visit each reachable vertex once in order of increasing height."""
    seen, todo = {root}, [root]
    while todo:
        for _, child, _ in todo.pop().edges:
            if child not in seen:
                seen.add(child)
                todo.append(child)
    return sorted(seen, key=lambda x: x.height)


def summaries(nodes):
    """Total path weights by profile, from each vertex to termination."""
    dist = {}
    for u in nodes:
        values = Counter()
        if u.end:
            values[EMPTY] = u.end
        for a, v, weight in u.edges:
            for p, count in dist[v].items():
                values[join(SINGLE[a], p)] += weight * count
        dist[u] = values
    return dist


def finish(root, nodes, block):
    """Consume a whole generation. The last letter must pop its last entry.

    At vertex v the output language for a nonfinal input letter a is the
    sum of prepending a to the push branch and following each a-edge for
    the pop branch. Compute one table of vertices per suffix of the block.
    """
    out = {}
    for v in nodes:
        end = sum(c * w.end for a, w, c in v.edges if a == block[-1])
        out[v] = Node(end) if end else ZERO
    for a in reversed(block[:-1]):
        prev = out
        out = {}
        for v in nodes:
            choices = [(c, prev[w]) for b, w, c in v.edges if a == b and prev[w] is not ZERO]
            if prev[v] is not ZERO:
                choices.append((1, Node(0, [(a, prev[v], 1)])))
            out[v] = linear(choices)
    return out[root]


def unfinished(root, nodes, block):
    """Profile totals when at least one old letter remains after this block."""
    live = {(root, EMPTY): 1}
    for a in block:
        new = Counter()
        for (v, pushed), count in live.items():
            new[v, join(pushed, SINGLE[a])] += count
            for b, w, c in v.edges:
                if b == a and w.edges:
                    new[w, pushed] += c * count
        live = new
    tails = summaries(nodes)
    result = Counter()
    for (v, pushed), count in live.items():
        for tail, coeff in tails[v].items():
            if tail != EMPTY:
                result[join(tail, pushed)] += coeff * count
    return result


def predecessors(p):
    """Profiles that could become p by appending its last letter."""
    h, digits, equal = p
    a = digits[-1]
    if h <= 5:
        choices = [digits[:-1]]
    elif h == 6:
        choices = (digits[:3] + bytes(t) for t in product(ALPHABET, repeat=2))
    else:
        choices = (digits[:3] + bytes([b]) for b in ALPHABET)
    for old in choices:
        e = equal - int(bool(old) and old[-1] == a)
        if 0 <= e < max(1, h-1):
            yield (h-1, old, e)


def reset(totals):
    """All words of profile p receive the same scaled weight totals[p]/5**h.

    Build the profile automaton backwards, including just profiles that
    can lead to a requested profile. Every word has a unique path.
    """
    if not totals:
        return ZERO
    layers = defaultdict(set)
    edges = defaultdict(list)
    for p in totals:
        layers[p[0]].add(p)
    for h in range(max(layers), -1, -1):
        for p in layers[h]:
            end, remainder = divmod(totals[p], 5**h)
            if remainder:
                raise ArithmeticError("incorrect scaling at reset")
            v = Node(end, edges[p])
            if not h:
                return v
            for old in predecessors(p):
                layers[h-1].add(old)
                edges[old].append((p[1][-1], v, 1))
    raise ValueError("unreachable queue profile")


def at(row, phase):
    # Before t generations are possible, all phases >= t-1 have identical
    # histories. The last entry stands for all those phases.
    return row[min(phase, len(row)-1)]


def add_scaled(dest, src, scale):
    for p, count in src.items():
        dest[p] += scale * count


def extend(rows, word, k=K):
    """Return the new row of generation starts and all current profile totals.

    rows[j-1] holds the automata at cut j. No queues are expanded into lists
    of words. Small k is used only for tests of the dynamic program.
    """
    t = len(word)
    if len(rows) + 1 != t or k < 1:
        raise ValueError("incorrect cut or phase count")
    totals, blocks = Counter(), []
    for j, row in enumerate(rows, 1):
        block = word[j:]
        scale = B**len(block)
        finished = []
        for c, root in enumerate(row):
            copies = k-c if c == len(row)-1 else 1
            nodes = vertices(root)
            add_scaled(totals, unfinished(root, nodes, block), scale * copies)
            finished.append(finish(root, nodes, block))
        blocks.append((scale, finished))

    start = Node(0, [(word[-1], ONE, D**t)])
    row = []
    for c in range(min(t, k)):
        prev = (c-1) % k
        old = linear((scale, at(group, prev)) for scale, group in blocks)
        if c == 0:
            old = reset(summaries(vertices(old))[old])
        root = linear([(1, start), (1, old)])
        row.append(root)
        copies = k-c if c == min(t, k)-1 else 1
        add_scaled(totals, summaries(vertices(root))[root], copies)
    return row, totals


def score(cert, state, names, totals, n, k=K):
    """Multiply the modified score by k * D**n * 4**n for an integer test."""
    if state < 0:
        return 0
    value = k * D**n * cert.cells[state] << (2*n)
    for (h, digits, equal), multiplicity in totals.items():
        index = state
        for a in digits:
            index = 5*index + names[a]
        cell = cert.cells[cert.offsets[min(h, 12)] + index]
        value -= (cell * multiplicity) << (2*n - h - equal)
    return value


def letters(cert):
    """Generate the same infinite word regardless of the requested length."""
    rows, word = [], b""
    state, names = 0, ALPHABET
    while True:
        for a in ALPHABET:
            target, renamed = cert.step(state, names, a)
            if target < 0:
                continue
            candidate = word + bytes([a])
            row, totals = extend(rows, candidate)
            if score(cert, target, renamed, totals, len(candidate)) > 0:
                state, names, word = target, renamed, candidate
                rows.append(row)
                yield a
                break
        else:
            raise ValueError("no positive child, check the input tables")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", nargs="?", type=int, default=12)
    parser.add_argument("--build", type=Path, default=BUILD)
    args = parser.parse_args()
    if args.length < 0:
        parser.error("length must be nonnegative")
    word = letters(Certificate(args.build))
    print("".join(str(next(word)) for _ in range(args.length)))
