"""Check the automaton algorithm against literal weighted queue histories."""
from collections import Counter
from itertools import islice, product
import unittest

from polynomial import B, D, EMPTY, K, extend, letters, score
from prefix import ALPHABET, BUILD, Certificate
from test_prefix import is_square

POLYNOMIAL_EXAMPLE = "010201030102012310340201"


def profile(x):
    digits = x if len(x) <= 5 else x[:3] + x[-1:]
    return len(x), digits, sum(a == b for a, b in zip(x, x[1:]))


def alternatives(q):
    if len(q) <= 5:
        yield q
        return
    for middle in product(ALPHABET, repeat=len(q)-4):
        other = q[:3] + bytes(middle) + q[-1:]
        if profile(other) == profile(q):
            yield other


def explicit(word, k):
    """Exponential simulation for small instances, independent of the DAGs."""
    old = Counter()
    for t, a in enumerate(word, 1):
        letter = bytes([a])
        new = Counter({(letter, b"", c): D**t for c in range(k)})
        for (front, back, c), mass in old.items():
            if not front:
                continue
            new[front, back+letter, c] += mass*B
            if front[0] != a:
                continue
            if len(front) > 1:
                new[front[1:], back, c] += mass*B
            elif c + 1 < k:
                new[back, b"", c+1] += mass*B
            else:
                share, remainder = divmod(mass*B, 5**len(back))
                if remainder:
                    raise ArithmeticError("nonintegral reset")
                for q in alternatives(back):
                    new[q, b"", 0] += share
        old = new
    counts = Counter()
    for (front, back, _), mass in old.items():
        counts[profile(front+back)] += mass
    return counts


def dynamic(word, k):
    rows = []
    for t in range(1, len(word)+1):
        row, totals = extend(rows, word[:t], k)
        rows.append(row)
    return totals


class Polynomial(unittest.TestCase):
    def test_all_short_words(self):
        for k in [1, 2, 3]:
            for xs in product(range(3), repeat=5):
                word = bytes(xs)
                self.assertEqual(dynamic(word, k), explicit(word, k), (word,k))

    def test_hidden_letters(self):
        # A single old letter can remain at the front for an entire block.
        # Test several replacements, including words with equal neighbors.
        for s in ["0123412031", "011232101", "012121210", "0123123102",
                  "0102120131", "00000000", "0123400123"]:
            word = bytes(map(int, s))
            for k in [1, 2, 4]:
                self.assertEqual(dynamic(word, k), explicit(word, k), (word,k))
        self.assertGreater(len(list(alternatives(bytes([1,2,3,4,1,2])))), 1)

    def test_true_completions(self):
        for s in ["00", "0101", "010212", "0123401234", "01234120123412", "001122"]:
            self.assertTrue(is_square(s))
            word = bytes(map(int, s))
            self.assertGreaterEqual(dynamic(word, K)[EMPTY], K * D**len(word))
        self.assertEqual(dynamic(bytes([0,1,0,2,1,2]), K), explicit(bytes([0,1,0,2,1,2]), K))

    def test_growth_and_choice(self):
        cert = Certificate(BUILD)
        word, rows = b"", []
        s, names, value = 0, ALPHABET, K * cert.cells[0]
        for chosen in map(int, POLYNOMIAL_EXAMPLE[:12]):
            children = []
            for a in ALPHABET:
                target, renamed = cert.step(s, names, a)
                w = word + bytes([a])
                row, totals = extend(rows, w)
                weight = score(cert, target, renamed, totals, len(w))
                children.append((weight, target, renamed, row))
            self.assertGreaterEqual(1000 * sum(x[0] for x in children), 3537*4*D*value)
            self.assertEqual(chosen, next(a for a in ALPHABET if children[a][0] > 0))
            value, s, names, row = children[chosen]
            rows.append(row)
            word += bytes([chosen])

    def test_polynomial_example(self):
        stream = letters(Certificate(BUILD))
        text = "".join(map(str, islice(stream, len(POLYNOMIAL_EXAMPLE))))
        self.assertEqual(text, POLYNOMIAL_EXAMPLE)
        paper = (BUILD.parent / "paper" / "shuffle-square-5.tex").read_text()
        self.assertIn(text, paper)
        for i in range(len(text)):
            for j in range(i+1, len(text)+1):
                self.assertFalse(is_square(text[i:j]), (i,j))


if __name__ == "__main__":
    unittest.main()
