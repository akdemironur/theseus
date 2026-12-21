"""Check the mutable meter with the pinned source and a short synthetic emission."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutable as m


class Mutable(unittest.TestCase):
    def setUp(self):
        self.code = m.read(m.EXAMPLES / "Flag.lean").decode().splitlines()
        self.log = [m.TRACE + "def layout := x", m.TRACE + "def inferred x := y",
                    *["field" for _ in range(5)], m.TRACE + "set_option x true in",
                    "set_option y true in", "theorem correct : spec := by", "tactic",
                    "'Demo.Flag.correct' depends on axioms: [propext, Classical.choice, Quot.sound]"]

    def test_coverage(self):
        r = m.charge(self.code, self.log)
        self.assertEqual(r["command"], m.total(r["inputs"].values()))
        self.assertEqual(r["command"]["lines"], 9)
        self.assertEqual(r["command"]["tokens"], 154)
        self.assertEqual(r["emitted"], m.total(r["fragments"].values()))

    def test_parts(self):
        for lines in [self.code * 2, self.code[:10] + self.code[11:]]:
            with self.assertRaises(ValueError):
                m.charge(lines, self.log)
        for lines in [self.log * 2, self.log[:-1], self.log[1:]]:
            with self.assertRaises(ValueError):
                m.charge(self.code, lines)

    def test_output(self):
        with tempfile.TemporaryDirectory() as path:
            out = Path(path)
            with self.assertRaisesRegex(ValueError, "invalid file Flag.log"):
                m.inventory(out)
            (out / "Flag.log").write_text("\n".join(self.log))
            with self.assertRaisesRegex(ValueError, "changed input Flag.log"):
                m.inventory(out)


if __name__ == "__main__":
    unittest.main()
