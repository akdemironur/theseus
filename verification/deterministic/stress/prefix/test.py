"""Static shapes and adverse inputs. No proof commands."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fixtures as f
import sample


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.gen = f.setup()

    def test_pairs(self):
        entries = f.catalog(self.gen)["entries"]
        self.assertEqual(len(entries), 10)
        for n in f.SIZES:
            eager, lazy = (f.fixture(self.gen, "prefix", n, a) for a in f.ARMS)
            self.assertEqual(eager[0]["statement"], lazy[0]["statement"])
            self.assertEqual(eager[0]["nodes"], [])
            self.assertIn("compose_recovery", eager[1]["Proof.lean"])
            recipe, files = lazy
            self.assertEqual(recipe["counts"]["completed"], n)
            self.assertEqual(files["prefix.hpp"].count("throw 7;"), 1)
            self.assertEqual(files["prefix.hpp"].count("noexcept { cell ="), n)
            self.assertEqual(files["prefix.hpp"].count("noexcept : cell(value)"), n)
            self.assertEqual(files["case.cpp"].count("NestedPair stack(state)"), 1)
            self.assertIn("prefix_plan", files["Proof.lean"])
            self.assertIn("record p 8000", files["Witness.lean"])
            nodes = recipe["nodes"]
            self.assertEqual(len(nodes), 2*n)
            self.assertEqual([op["block"] for op in nodes[n:]], list(range(n+2, 2, -1)))
            self.assertEqual([op["dtor"] for op in nodes[n:]],
                             [f.dtor(op["name"]) for op in reversed(nodes[:n])])

    def test_stale(self):
        with self.assertRaisesRegex(ValueError, "unassigned"):
            f.fixture(self.gen, "prefix", 3, "eager")
        header, _ = f.cpp(4)
        with self.assertRaisesRegex(ValueError, "initializer order"):
            f.propose(header.replace("high1(value)", "high2(value)"))
        with self.assertRaisesRegex(ValueError, "field order"):
            f.propose(header.replace("Inner high1;", "Outer high1;"))

    def test_inventory(self):
        for i in range(len(f.EXPECTED)):
            with self.assertRaisesRegex(ValueError, "root"):
                f.roots(f.EXPECTED[:i] + f.EXPECTED[i+1:])
        with self.assertRaisesRegex(ValueError, "root"):
            f.roots(f.EXPECTED + ["caller"])

    def test_failure_is_not_a_control(self):
        self.assertFalse(sample.wrong("Wrong.lean:1:1: error: missing import"))
        self.assertFalse(sample.wrong("Wrong.lean:1:1: error: Type mismatch\n  linked.left\n24"))
        self.assertFalse(sample.wrong("out of memory"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
