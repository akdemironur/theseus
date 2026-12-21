"""Static shape and negative controls for all twenty recipes."""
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
        book = f.catalog(self.gen)
        self.assertEqual(len(book["entries"]), 20)
        for axis in f.AXES:
            for n in f.SIZES:
                is_call = axis == "calls"
                meta, sources = f.fixture(self.gen, axis, n, "lazy")
                body = sources["case.cpp"]
                self.assertEqual(body.count("q.try_push(7)"), n if is_call else 0)
                self.assertEqual(body.count("int keep"), 0 if is_call else n)
                self.assertEqual(body.count("q.try_pop(keep0)"), 0 if is_call else 1)
                self.assertEqual(body.count("int data[16] = {};"), 1)
                self.assertEqual(body.count("IntQueue q(data, 16);"), 1)
                self.assertEqual(len(meta["nodes"]), n + (3 if is_call else 4))
                self.assertIn("queue_plan spec [", sources["Proof.lean"])
                self.assertIn("· = 24", sources["Wrong.lean"])

    def test_reject_changed_source(self):
        _, sources = f.fixture(self.gen, "calls", 4, "lazy")
        with self.assertRaisesRegex(ValueError, "unsupported statement"):
            f.propose(sources["case.cpp"].replace("push(7)", "push(8)"))
        with self.assertRaisesRegex(ValueError, "unassigned case"):
            f.fixture(self.gen, "calls", 5, "lazy")

    def test_missing_and_duplicate(self):
        for i in range(len(f.EXPECTED)):
            with self.assertRaisesRegex(ValueError, "root"):
                f.roots(f.EXPECTED[:i] + f.EXPECTED[i+1:])
        with self.assertRaisesRegex(ValueError, "root"):
            f.roots(f.EXPECTED + ["caller"])

    def test_crash_is_no_control(self):
        for arm in f.ARMS:
            self.assertFalse(sample.wrong(arm, "Wrong.lean:1:1: error: missing import"))
            self.assertFalse(sample.wrong(arm, "out of memory"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
