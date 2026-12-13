"""Test random access and the boundaries of the indexed family."""
from fractions import Fraction
from itertools import islice, product
from math import ceil
import unittest

from indexed import decode, encode, size
from polynomial import letters
from prefix import BUILD, Certificate
from test_prefix import is_square


class Indexing(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cert = Certificate(BUILD)

    def test_size(self):
        for n in [0, 1, 2, 12, 100, 1000]:
            self.assertEqual(size(n), ceil(Fraction(3537, 1000)**n))
        with self.assertRaises(ValueError):
            size(-1)

    def test_all_small_indices_and_words(self):
        for n in range(5):
            encoded = [encode(self.cert, n, i) for i in range(size(n))]
            self.assertEqual(encoded, sorted(set(encoded)))
            recovered = []
            for digits in product("01234", repeat=n):
                word = "".join(digits)
                try:
                    index = decode(self.cert, word)
                except ValueError:
                    continue
                self.assertEqual(index, len(recovered))
                self.assertEqual(word, encoded[index])
                for i in range(n):
                    for j in range(i+1, n+1):
                        self.assertFalse(is_square(word[i:j]))
                recovered.append(word)
            self.assertEqual(recovered, encoded)

    def test_boundaries(self):
        greedy = "".join(map(str, islice(letters(self.cert), 12)))
        self.assertEqual(encode(self.cert, 12, 0), greedy)
        self.assertEqual(size(12), 3833723)
        for i in [0, 1, 1000000, size(12)-1]:
            word = encode(self.cert, 12, i)
            self.assertEqual(len(word), 12)
            self.assertEqual(decode(self.cert, word), i)
            for a in range(12):
                for b in range(a+1, 13):
                    self.assertFalse(is_square(word[a:b]))
        self.assertEqual(encode(self.cert, 12, 1000000), "120412141310")
        for i in [-1, size(12)]:
            with self.assertRaises(ValueError):
                encode(self.cert, 12, i)
        for text in ["4", "00", "010212", "5", "abc"]:
            with self.assertRaises(ValueError):
                decode(self.cert, text)


if __name__ == "__main__":
    unittest.main()
