"""Check all forbidden proof words, including quoted and interpolated text."""
import unittest

from audit import FORBIDDEN


class Surface(unittest.TestCase):
    def test_shortcuts(self):
        for word in ("sorry sorryAx admit partial unsafe axiom native_decide implemented_by "
                     "ofReduceBool ofReduceNat").split():
            for body in [word, f"by {word}", f'logInfo m!"{{by {word}}}"', f"-- {word}"]:
                with self.subTest(body=body):
                    self.assertEqual(FORBIDDEN.search(body)[0], word)

    def test_identifiers(self):
        self.assertIsNone(FORBIDDEN.search("sorryFollows axioms partially unsafe_name"))


if __name__ == "__main__":
    unittest.main()
