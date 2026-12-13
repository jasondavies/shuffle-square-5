"""Index the family of ceil(3.537**n) free words in the corollary."""
from argparse import ArgumentParser
from pathlib import Path

from polynomial import B, D, K, extend, score
from prefix import ALPHABET, BUILD, Certificate

NUM, DEN = 3537, 1000
assert B == 5 * NUM


def size(length):
    """Number of indices at a nonnegative length, using exact arithmetic."""
    if length < 0:
        raise ValueError("length must be nonnegative")
    return -(-NUM**length // DEN**length)


def _walk(cert, n, *, index=None, text=None):
    """Follow nested intervals, either by index or by a prescribed word."""
    left, right = 0, size(n)
    if index is not None and not left <= index < right:
        raise ValueError(f"index must be in [0, {right})")
    prefix, rows = b"", []
    state, names = 0, ALPHABET
    for t in range(1, n+1):
        # score() includes K D^t 4^t. Divide it out and normalize by V(empty).
        multiplier = NUM**(n-t)
        divisor = DEN**(n-t) * cert.cells[0] * K * (4*D)**t
        for a in ALPHABET:
            target, renamed = cert.step(state, names, a)
            if target < 0:
                continue
            word = prefix + bytes([a])
            row, totals = extend(rows, word)
            value = score(cert, target, renamed, totals, t)
            if value <= 0:
                continue
            count = (multiplier*value + divisor-1) // divisor
            # Trim the last interval to the remaining space in the parent.
            stop = min(right, left + count)
            take = index < stop if index is not None else text[t-1] == str(a)
            if take:
                prefix, state, names, right = word, target, renamed, stop
                rows.append(row)
                break
            left = stop
            if left == right:
                raise ValueError("word is outside the indexed family")
        else:
            raise ArithmeticError("child capacities do not cover the parent")
    if right != left + 1:
        raise ArithmeticError("leaf capacity exceeds one")
    return "".join(map(str, prefix)), left


def encode(cert, length, index):
    return _walk(cert, length, index=index)[0]


def decode(cert, text):
    if any(x not in "01234" for x in text):
        raise ValueError("expected a word over 01234")
    return _walk(cert, len(text), text=text)[1]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=BUILD)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("size").add_argument("length", type=int)
    enc = commands.add_parser("encode")
    enc.add_argument("length", type=int)
    enc.add_argument("index", type=int)
    commands.add_parser("decode").add_argument("word")
    args = parser.parse_args()
    try:
        if args.command == "size":
            print(size(args.length))
        elif args.command == "encode":
            print(encode(Certificate(args.build), args.length, args.index))
        else:
            print(decode(Certificate(args.build), args.word))
    except ValueError as err:
        parser.error(str(err))
