"""Process accounting and exact job budgets. Uses only tiny local child processes."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import jobcost as j
import review
import trial


class ProcessCosts(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)

    def run_child(self, code):
        self.args = [sys.executable, "-I", "-B", "-c", code]
        return trial.job(self.root, "child", self.root, self.args)

    def data(self):
        cmd, row = [json.loads((self.root / ("child." + name)).read_bytes())
                    for name in ("cmd", "status")]
        for channel in ("stdout", "stderr"):
            self.assertEqual(row[channel], trial.digest(self.root / ("child." + channel)))
        return cmd, row

    def test_verified(self):
        self.assertEqual(self.run_child("print(7)"), ("7\n", ""))
        cmd, row = self.data()
        checked, status = j.successful(cmd, row, measured=True)
        self.assertEqual(row["usage"]["outcome"], "passed")
        self.assertEqual(checked["timeout"], 240)
        self.assertEqual(review.checked(self.root, "child", self.root, self.args)[0], ["7"])
        self.assertEqual(j.successful(checked, status), (checked, status))
        for c, r in [(cmd, status), (checked, row), (cmd, dict(row, code=False)),
                     (cmd, dict(row, elapsedNs=row["elapsedNs"] + 1))]:
            with self.assertRaises(ValueError):
                j.successful(c, r)
        with self.assertRaisesRegex(ValueError, "missing process"):
            j.successful(checked, status, measured=True)
        for key, v in [("outcome", "timeout"), ("killed", 0), ("peakKiB", 0), ("userUs", -1),
                       ("systemUs", False), ("loadMilli", [-1, 1, 2]), ("pid", True), ("utcNs", 0)]:
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "process status"):
                j.successful(cmd, dict(row, usage={**row["usage"], key:v}))

    def test_serial(self):
        self.run_child("pass")
        cmd, row = self.data()
        _, old = j.successful(cmd, row)
        start = row["usage"]["endNs"]
        later = dict(row, usage=dict(row["usage"], startNs=start, endNs=start+row["elapsedNs"]))
        j.serial([row, later])
        j.serial([old, old])
        for items in [[old, row], [row, old], [later, row], [row, row]]:
            with self.assertRaises(ValueError):
                j.serial(items)

    def test_exact_deadline(self):
        cmd = dict(timeout=240)
        end = 240_000_000_000
        row = dict(cmd, elapsedNs=end, code=0)
        j.successful(cmd, row)
        for v in (True, 0, -1, 2.1, end + 1, end + 999999999, end + 10**9):
            with self.subTest(v=v), self.assertRaisesRegex(ValueError, "elapsed"):
                j.successful(cmd, dict(row, elapsedNs=v))
        with self.assertRaisesRegex(ValueError, "deadline"):
            j.successful(dict(timeout=241), row)

    def test_timeout(self):
        with patch.object(j, "LIMIT", 1), self.assertRaisesRegex(ValueError, "child timeout"):
            self.run_child("import os,time; os.write(1,b'before'); os.close(1); time.sleep(20)")
        cmd, row = self.data()
        self.assertEqual((self.root / "child.stdout").read_bytes(), b"before")
        self.assertEqual((row["usage"]["outcome"], row["usage"]["killed"]), ("timeout", True))
        self.assertLess(row["code"], 0)
        with self.assertRaises(ValueError):
            j.successful(cmd, row)

    def test_failed(self):
        with self.assertRaisesRegex(ValueError, "child failed"):
            self.run_child("import sys; print('failed', file=sys.stderr); sys.exit(7)")
        cmd, row = self.data()
        self.assertEqual(row["code"], 7)
        self.assertEqual(row["usage"]["outcome"], "failed")
        with self.assertRaisesRegex(ValueError, "process status"):
            j.successful(cmd, row)

    def test_launch(self):
        with self.assertRaisesRegex(ValueError, "child launch-error"):
            trial.job(self.root, "child", self.root, [self.root / "missing"])
        cmd, row = self.data()
        self.assertEqual(row["usage"]["outcome"], "launch-error")
        self.assertIsNone(row["code"])
        with self.assertRaisesRegex(ValueError, "incomplete"):
            j.successful(cmd, row)


if __name__ == "__main__":
    unittest.main()
