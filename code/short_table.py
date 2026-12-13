"""Build the 12-letter cutoff DFA for the certificate search.

The verifier reconstructs the language separately. The generator and Lean encoder
both take the resulting transition table as input.
"""
from itertools import combinations, product


def canon(w):
    ids = {}
    return tuple(ids.setdefault(x, len(ids)) for x in w)


def minimal_squares():
    small = set()
    for k in range(1, 7):
        # In a minimal square one copy is strictly ahead until the end.
        # The two copies can therefore be numbered in this order.
        masks = []
        for left in combinations(range(2*k), k):
            h = j = 0
            order = []
            for i in range(2*k):
                if i in left:
                    order.append(h)
                    h += 1
                else:
                    order.append(j)
                    j += 1
                if j >= h and i < 2*k-1:
                    break
            else:
                masks.append(order)
        for root in product(range(5), repeat=k):
            if canon(root) != root:
                continue
            for mask in masks:
                w = tuple(root[i] for i in mask)
                if not any(canon(w[j:j+d]) in small
                           for d in range(2, 2*k, 2)
                           for j in range(2*k-d+1)):
                    small.add(w)
    return small


def table():
    bad = minimal_squares()
    prefixes = sorted({w[:j] for w in bad for j in range(len(w))})
    index = {s: i for i, s in enumerate(prefixes)}
    assert len(prefixes) == 1394
    print(len(index))
    for s in prefixes:
        for c in range(5):
            w = s+(c,)
            for i in range(len(w)+1):
                t = canon(w[i:])
                if t in bad:
                    print(-1, *range(5))
                    break
                if t in index:
                    renaming = canon(w[i:]+tuple(range(5)))[-5:]
                    print(index[t], *renaming)
                    break


if __name__ == "__main__":
    table()
