"""Static catalog and audit controls only. No proof jobs."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fixtures as f
import sample


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.gen = f.setup()

    def test_catalog(self):
        book = f.catalog(self.gen)
        self.assertEqual(len(book["entries"]), 10)
        self.assertFalse(any(book[k] for k in ("fresh", "repeat", "acceptance", "timings")))
        for n in f.SIZES:
            eager, old = f.fixture(self.gen, n, "eager")
            lazy, src = f.fixture(self.gen, n, "lazy")
            original = self.gen.reference("depth", n)[0]
            self.assertEqual(old["Proof.lean"], original["Proof.lean"])
            self.assertEqual(src["adjust.hpp"], original["adjust.hpp"])
            self.assertEqual(src["Caller.lean"], original["Caller.lean"])
            self.assertEqual(eager["statement"], lazy["statement"])
            self.assertIn(lazy["statement"], src["Proof.lean"])
            self.assertIn("branch_plan link [", src["Proof.lean"])
            self.assertNotIn("cpp_verify", src["Proof.lean"])
            self.assertEqual(src["Wrong.lean"].replace("· = 2", "· = 1"), src["Caller.lean"])
            self.assertEqual(eager["nodes"], [])
            answers = [node["path"] for node in lazy["nodes"] if node["instruction"] == "answer"]
            self.assertEqual(answers, ["T"*n] + ["T"*i + "F" for i in reversed(range(n))])
            self.assertEqual(len(lazy["nodes"]), 5 if n == 1 else 4*n + 3)
            steps = [node["instruction"] for node in lazy["nodes"]]
            if n > 1:
                self.assertEqual(steps[1:3], ["resume", "scope"])
                self.assertEqual(steps.count("scope"), n)
            for node in lazy["nodes"]:
                if node["instruction"].startswith(("outer ", "nested ")):
                    self.assertEqual(src["adjust.hpp"].splitlines()[node["line"]-1],
                                     "  if (x < " + node["instruction"].split()[1] + ")")

    def test_bad_source(self):
        h = self.gen.reference("depth", 2)[0]["adjust.hpp"]
        for bad in (h.replace("< 2", "< 1"), h.replace("++", "--"), h.replace("x;", "y;"), h[:-4]):
            with self.assertRaises(ValueError):
                f.propose(bad)
        for n in (0, True, 3, 17):
            with self.assertRaises(ValueError):
                f.fixture(self.gen, n, "lazy")

    def test_roots(self):
        src = f.fixture(self.gen, 2, "lazy")[1]["Audit.lean"]
        def reports(names):
            return "".join(f"'Stress.{name}' depends on axioms: [propext]\n" for name in names)
        names = f.EXPECTED
        self.assertEqual(sample.audit(self.gen, src, reports(names)), names)
        for i in range(len(names)):
            with self.assertRaisesRegex(ValueError, "root"):
                sample.audit(self.gen, src, reports(names[:i] + names[i+1:]))
        for bad in (names[::-1], names + names[:1]):
            with self.assertRaisesRegex(ValueError, "root"):
                sample.audit(self.gen, src, reports(bad))
        with self.assertRaisesRegex(ValueError, "unexpected axiom"):
            sample.audit(self.gen, src, reports(names).replace("propext", "sorryAx", 1))


if __name__ == "__main__":
    unittest.main()
