"""Read the public job once per control with only in-memory changes."""
from pathlib import Path
import json
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_ranked as check


class Rejected(unittest.TestCase):
    def reject(self, path, content, reason):
        read = Path.read_bytes
        with patch.object(check, "support", return_value="outside control"), \
                patch.object(Path, "read_bytes", lambda p: content.encode() if path == p else read(p)), \
                self.assertRaisesRegex(ValueError, reason):
            check.review(root)

    def test_winner_edge(self):
        for case in check.CASES:
            _, rows = check.read(root / "nodes" / (case.name.lower() + ".dag.json"))
            check.rank(case, rows)
            # Leave the oldRanking name and its actual application in the DAG.
            # Redirect just the fresh proof to the preceding reflexive field.
            node = rows[-1][3]
            for _ in range(2):
                node = rows[node][1]
            rows[node][2] = rows[rows[node][1]][2]
            with self.assertRaisesRegex(ValueError, "wrong winner proof"):
                check.rank(case, rows)

    def test_old_proof(self):
        p = root / "declaration/MeasuredReset.lean"
        self.reject(p, check.text(p).replace("oldRanking a", "rfl"), "ambiguous replacement")

    def test_same_length_getter(self):
        p = root / "subproof/getterA.dag.json"
        self.reject(p, check.text(p).replace("Observers", "ObserXers"), "different consumer data")

    def test_shadow(self):
        p = root / "subproof-logs/MeasuredCount.cmd"
        row = check.read(p)
        row["env"]["LEAN_PATH"] += ":" + str(root / "original" / check.src.LIB)
        self.reject(p, json.dumps(row), "command MeasuredCount")

    def test_stdout(self):
        p = root / "declaration-logs/MeasuredReset.stdout"
        self.reject(p, check.text(p).replace("Nested.enter", "Nested.other"), "different command or output")

    def test_cost(self):
        p = root / "subproof.json"
        row = check.read(p)
        row["Count"]["costs"]["validation"] -= 1
        self.reject(p, json.dumps(row), "incorrect totals")


if __name__ == "__main__":
    root = Path(sys.argv.pop(1)).resolve(strict=True)
    unittest.main()
