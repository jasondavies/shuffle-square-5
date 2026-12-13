"""Encode a transition table and integer weights for Lean's include_str.

Input cells are unsigned 32-bit little endian. Each output cell is a
fixed-width Ascii85 group, including zero. The Lean checker treats this
entire string as untrusted witness data.
"""
from array import array
from base64 import a85encode
from pathlib import Path
import sys

STATES = 1394


def ascii85(cells):
    if cells.itemsize != 4:
        raise ValueError("expected a 32-bit unsigned int")
    if sys.byteorder == "little":
        cells.byteswap()
    # The default encoding shortens the all-zero group to 'z'.
    return a85encode(cells).replace(b"z", b"!!!!!")


def pack(transitions, weights, target):
    values = [int(v) for v in transitions.read_text().split()]
    if values[0] != STATES or len(values) != 1 + STATES * 30:
        raise ValueError("unexpected transition table size")
    edges = array("I", (STATES if x == -1 else x for x in values[1:]))
    with weights.open("rb") as inp, target.open("wb") as out:
        out.write(ascii85(edges))
        while chunk := inp.read(2**18):
            cells = array("I")
            cells.frombytes(chunk)
            if sys.byteorder == "big":
                cells.byteswap()
            out.write(ascii85(cells))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: python3 pack.py short.table proof.bin certificate.txt")
    pack(*(Path(p) for p in sys.argv[1:]))
