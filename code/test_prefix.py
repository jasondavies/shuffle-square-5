"""Check the worked example and test its factors by direct two-copy splits."""
from collections import Counter
from itertools import islice
import unittest

from prefix import ALPHABET, BUILD, Certificate, advance, letters

EXAMPLE = "010201030102012310340103010201030401031201210213"


def is_square(word):
    """Try both assignments of every position, pruning incompatible prefixes."""
    n = len(word)
    if not n or any(k % 2 for k in Counter(word).values()):
        return False

    def visit(left, right):
        if len(left) > n // 2 or len(right) > n // 2:
            return False
        if not (left.startswith(right) or right.startswith(left)):
            return False
        i = len(left) + len(right)
        if i == n:
            return left == right
        return visit(left + word[i], right) or visit(left, right + word[i])

    return visit("", "")


class Example(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cert = Certificate(BUILD)

    def test_first_step(self):
        scores = []
        for a in ALPHABET:
            target, renamed = self.cert.step(0, ALPHABET, a)
            score = self.cert.score(target, renamed, advance(Counter(), a), 1)
            self.assertEqual(score, 4 * 707468364)
            scores.append(score)
        self.assertEqual(sum(scores), 4 * 3537341820)

    def test_example(self):
        generated = "".join(map(str, islice(letters(self.cert), len(EXAMPLE))))
        self.assertEqual(generated, EXAMPLE)
        paper = (BUILD.parent / "paper" / "shuffle-square-5.tex").read_text()
        self.assertIn(generated, paper)

    def test_all_factors(self):
        self.assertTrue(is_square("010212"))
        self.assertTrue(is_square("00"))
        self.assertFalse(is_square("0110"))
        self.assertFalse(is_square(""))
        for i in range(len(EXAMPLE)):
            for j in range(i + 1, len(EXAMPLE) + 1):
                self.assertFalse(is_square(EXAMPLE[i:j]), (i, j))


if __name__ == "__main__":
    unittest.main()
