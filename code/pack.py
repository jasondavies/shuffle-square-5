"""Turn the two generated files into compact natural number literals for Lean.

This is an untrusted encoder. The checker verifies even the extra upper
bounds computed here for pops whose successors are only partly known.
"""
from array import array
from itertools import zip_longest
from pathlib import Path
import sys

STATES = 1394
WIDTH = [1, 5, 25, 125, 625, 3125] + [625] * 7


def bounds(row):
    """Maximize over the unknown middle given the first two and last digits."""
    step = len(row) // 25
    return [max(row[i + a:i + step:5]) for i in range(0, len(row), step)
            for a in range(5)]


def block(cells):
    """Pack two 44-bit digits per eleven bytes."""
    it = iter(cells)
    return b"".join((x + (y << 44)).to_bytes(11, "little")
                    for x, y in zip_longest(it, it, fillvalue=0))


def pack(transitions, weights, target):
    lines = transitions.read_text().splitlines()
    if int(lines[0]) != STATES or len(lines) != 1 + 5 * STATES:
        raise ValueError("unexpected state count")
    edges = [list(map(int, line.split())) for line in lines[1:]]
    edges.extend([[STATES, 0, 1, 2, 3, 4]] * 5)
    data = array("I")
    data.frombytes(weights.read_bytes())
    if sys.byteorder == "big":
        data.byteswap()
    if data.itemsize != 4 or len(data) != STATES * sum(WIDTH):
        raise ValueError("expected certificate of 32-bit unsigned integers")

    with target.open("wb") as out:
        for s in range(STATES + 1):
            targets = names = 0
            for a, (t, *p) in enumerate(edges[5*s:5*s+5]):
                targets |= (STATES if t == -1 else t) << (11*a)
                for b, c in enumerate(p):
                    names |= c << (3*(5*a + b))
            out.write(targets.to_bytes(7, "little"))
            out.write(names.to_bytes(10, "little"))
            rows, offset = [], 0
            for k in WIDTH:
                begin = offset + k*s
                rows.append(data[begin:begin + k] if s < STATES else [0]*k)
                offset += k*STATES
            for row in rows[:6]:
                out.write(block(row))
            out.write(block(x for row in rows[6:] for x in row))
            # At capped height twelve a pop can stay at height twelve.
            upper = [bounds(r) for r in rows[5:12]]
            upper[-1] = list(map(max, upper[-1], bounds(rows[12])))
            out.write(block(x for row in upper for x in row + [0]*500))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: python3 pack.py short.table proof.bin packed.bin")
    pack(*(Path(p) for p in sys.argv[1:]))
