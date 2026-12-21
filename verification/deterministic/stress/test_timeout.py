"""Retained prefix proof cutoff. No compilation or replay."""
from pathlib import Path
import json
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c


class Cutoff(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = c.inventory(args.out.resolve())
        cls.expected = c.expected(args)

    def test_cutoff(self):
        row = c.timeout(self.files, self.expected)
        self.assertFalse(row["receipt"] or row["replay"] or row["acceptance"])
        self.assertEqual(row["status"], "proof-timeout")
        with self.assertRaisesRegex(ValueError, "stage inventory"):
            c.validate(self.files, self.expected)

    def test_changed_cut(self):
        for mod in (dict(wall_s=239.99), dict(returncode=1), dict(timeout=False),
                    dict(stage="link"), dict(peak_kib=1), dict(command=[]), dict(log="0"*64)):
            rows = json.loads(self.files["stages.json"])
            rows[-1].update(mod)
            files = dict(self.files, **{"stages.json": c.encode(rows)})
            with self.subTest(mod=mod), self.assertRaises(ValueError):
                c.timeout(files, self.expected)

    def test_changed_predecessor(self):
        rows = json.loads(self.files["stages.json"])
        rows[-2].update(returncode=1)
        with self.assertRaisesRegex(ValueError, "stage status program"):
            c.timeout({**self.files, "stages.json": c.encode(rows)}, self.expected)
        with self.assertRaisesRegex(ValueError, "artifact library"):
            c.timeout({**self.files, "Library.olean": b""}, self.expected)
        with self.assertRaisesRegex(ValueError, "changed input Proof"):
            c.timeout({**self.files, "Proof.lean": b""}, self.expected)

    def test_later_artifacts(self):
        for name in ("Proof.olean", "summary.json", "proof.json", "audit.log"):
            with self.subTest(file=name), self.assertRaisesRegex(ValueError, "stopped payload"):
                c.timeout({**self.files, name: b"x"}, self.expected)

    def test_other_error(self):
        rows = json.loads(self.files["stages.json"])
        log = b"Proof.lean:2:0: error: unknown declaration\n"
        rows[-1]["log"] = c.digest(log)
        with self.assertRaisesRegex(ValueError, "proof stop"):
            c.timeout({**self.files, "proof.log": log, "stages.json": c.encode(rows)}, self.expected)


if __name__ == "__main__":
    args = c.arguments()
    unittest.main(argv=[sys.argv[0]])
