"""Print a prefix of the infinite word from the positive-score rule.

Use exact integers throughout. This direct implementation keeps every
distinct pending queue together with its multiplicity. Its memory use
can grow exponentially, so start with a short length.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter
from pathlib import Path
import sys

ALPHABET = bytes(range(5))
BUILD = Path(__file__).resolve().parents[1] / "build"


def advance(queues, a):
    """Start a new suffix, push on every queue, and pop where possible."""
    letter = bytes([a])
    result = Counter({letter: 1})
    for q, multiplicity in queues.items():
        if not q:
            continue
        result[q + letter] += multiplicity
        if q[0] == a:
            result[q[1:]] += multiplicity
    return result


class Certificate:
    def __init__(self, directory):
        lines = (directory / "short.table").read_text().splitlines()
        self.states = int(lines[0])
        self.edges = []
        for line in lines[1:]:
            s, *rename = map(int, line.split())
            self.edges.append((s, bytes(rename)))
        self.cells = array("I")
        self.cells.frombytes((directory / "proof.bin").read_bytes())
        if sys.byteorder == "big":
            self.cells.byteswap()
        self.offsets = [0]
        size = self.states
        for height in range(1, 13):
            self.offsets.append(size)
            size += self.states * 5**(height if height < 6 else 4)
        if len(self.cells) != size or len(self.edges) != 5 * self.states:
            raise ValueError("unexpected certificate dimensions")

    def step(self, state, names, a):
        target, renaming = self.edges[5 * state + names[a]]
        return target, bytes(renaming[x] for x in names)

    def score(self, state, names, queues, length):
        """Scale the score at length n by 2^(2n), clearing every denominator."""
        if state < 0:
            return 0
        total = self.cells[state] << (2 * length)
        for q, multiplicity in queues.items():
            digits = q if len(q) < 6 else q[:3] + q[-1:]
            code = state
            for x in digits:
                code = 5 * code + names[x]
            weight = self.cells[self.offsets[min(len(q), 12)] + code]
            equal = sum(a == b for a, b in zip(q, q[1:]))
            total -= (multiplicity * weight) << (2 * length - len(q) - equal)
        return total


def letters(cert):
    """At each step take the least letter with positive score."""
    state, names, queues = 0, ALPHABET, Counter()
    n = 0
    while True:
        n += 1
        for a in ALPHABET:
            target, renamed = cert.step(state, names, a)
            if target < 0:
                continue
            candidates = advance(queues, a)
            if cert.score(target, renamed, candidates, n) > 0:
                state, names, queues = target, renamed, candidates
                yield a
                break
        else:
            raise ValueError("no positive child, check the input tables")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", nargs="?", type=int, default=48)
    parser.add_argument("--build", type=Path, default=BUILD)
    args = parser.parse_args()
    if args.length < 0:
        parser.error("length must be nonnegative")
    word = letters(Certificate(args.build))
    print("".join(str(next(word)) for _ in range(args.length)))
