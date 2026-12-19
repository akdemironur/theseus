"""Controls for the second recheck and assisted selection. No proof execution."""
from collections import defaultdict
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

TOP = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOP / "scripts"))
import framework_transfer_repair as repair

H, T = repair.H, repair.T
FILES = ["streams", "predictions", "inputs", "attempt", "assist"]


class Repairs(unittest.TestCase):
    def test_exact_diagnostics(self):
        rows, logs = defaultdict(dict), {}
        for mod, n in [("ArrayObserve", 19), ("DynamicBranch", 10)]:
            for i in range(n):
                key = mod + str(i)
                rows[key][mod] = dict(status="unclassified failure", stage="proof")
                logs[Path(key) / mod / "proof.log"] = (
                    "error: `if_pos` has been deprecated: Use `ite_eq_left` instead\n"
                    "error: `if_neg` has been deprecated: Use `ite_eq_right` instead\n"
                ) * (1 if n == 19 else 2)
        with patch.object(Path, "read_text", lambda path: logs[path]):
            T.deprecations(Path("."), rows)
            for bad in ("", "error: unrelated failure\n"):
                with patch.dict(logs, {next(iter(logs)): bad}), self.assertRaisesRegex(ValueError, "diagnostics"):
                    T.deprecations(Path("."), rows)
            rows.pop("ArrayObserve0")
            with self.assertRaisesRegex(ValueError, "count"):
                T.deprecations(Path("."), rows)

    def test_corrections(self):
        paths = [f"{T.ROUND}/{f}/oracle.py" for f in T.ORDERS]
        paths += [f"{T.ROUND}/{m}.py" for m in FILES]
        readers = H.load_readers(TOP, paths)
        assist, initial = readers["assist"], readers["attempt"]
        for family in T.ORDERS:
            original = initial.modules(family, TOP / T.ROUND / "providers")
            prepared = assist.modules(family)
            self.assertEqual(original.keys(), prepared.keys())
            self.assertEqual({k for k in original if original[k] != prepared[k]}, repair.CHANGED[family])
            for name in repair.CHANGED[family]:
                with self.assertRaisesRegex(ValueError, "site"):
                    assist.correct(name, prepared[name])
                self.assertNotIn(b"if_pos", prepared[name])
                self.assertNotIn(b"if_neg", prepared[name])


if __name__ == "__main__":
    unittest.main()
