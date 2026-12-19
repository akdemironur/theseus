"""Deterministic cost controls. Optionally calibrate against the built pilot."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import sys
import unittest

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "scripts"))
import framework_cost as cost


class Controls(unittest.TestCase):
    def test_same_line_not_summed(self):
        interval = {"path": "example.lean", "lines": [2, 4], "category": "proof"}
        with patch.object(cost.launch, "lines", return_value=[""] * 5):
            self.assertEqual(cost.rows(cost.expand([interval, interval])), [interval])
            with self.assertRaisesRegex(ValueError, "conflicting"):
                cost.expand([interval, dict(interval, category="spec")])

    def test_meta_charge(self):
        for keyword in ("@[tactic cppClient]", "syntax", "macro_rules", "open Lean Meta"):
            self.assertTrue(cost.SPECIAL.search(keyword))

    def test_imports(self):
        self.assertEqual(cost.imports({"A": ["B", "C"], "C": ["B"], "B": []}, ["A"]),
                         {"A", "B", "C"})

    def test_adapter(self):
        attempt = dict(claim="open", module="A", hints=[])
        p = dict(cases=[dict(id="example", link="link", attempts=[attempt])])
        graph = {"open": ("A.lean", "theorem", 1, 2, []),
                 "new": ("B.lean", "theorem", 1, 2, ["open"]),
                 "link": ("Link.lean", "theorem", 1, 3, ["new"])}
        tasks = {"example": {"adapters": ["old"]}}
        with self.assertRaisesRegex(ValueError, "missing adapters"):
            cost.collect(p, tasks, {}, graph)
        with self.assertRaisesRegex(ValueError, "unused adapter"):
            cost.collect(p, tasks, dict(bindings={"example": {"old": "notUsed"}}), graph)
        chosen, _, _ = cost.collect(p, tasks, dict(bindings={"example": {"old": "new"}}), graph)
        self.assertEqual(chosen["example"], {"new", "open"})
        with self.assertRaisesRegex(ValueError, "missing adapters"):
            cost.collect(p, tasks, dict(bindings={"example": {"unrelated": "new"}}), graph)
        attempt["hints"] = ["notUsed"]
        with self.assertRaisesRegex(ValueError, "unaccounted hint"):
            cost.collect(p, tasks, dict(bindings={"example": {"old": "new"}}), graph)

    def test_frozen(self):
        with TemporaryDirectory() as temp:
            path = Path(temp)
            (path / "Task.lean").write_text("import Lib\n\ndef spec := 1\n")
            inv = {"files": {"Task.lean": cost.digest(path / "Task.lean")}}
            entry = dict(path="Task.lean", category="spec", lines=[3, 3])
            with patch.object(cost, "digest", side_effect=[inv["files"]["Task.lean"], "changed"]), \
                 patch.object(cost.launch, "lines", return_value=["def spec := 1"]):
                self.assertEqual(cost.frozen(entry, path, inv, [])["lines"], [1, 1])
            with patch.object(cost, "digest", side_effect=[inv["files"]["Task.lean"], "changed"]), \
                 patch.object(cost.launch, "lines", return_value=["def spec := 2"]), \
                 self.assertRaisesRegex(ValueError, "review moved"):
                cost.frozen(entry, path, inv, [])


def calibration(folder):
    previous = cost.read(BASE / "verification/measurement-direct.json")["charges"]["costs"]
    now = cost.read(folder / "spans.json")["costs"]
    for k in ("reference.body", "reference.client"):
        if cost.expand(now[k]) != cost.expand(previous[k]):
            raise ValueError(f"different declaration coverage for {k}")
    print("Reference body and client declaration charges reproduced")


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--calibrate", type=Path)
    args = p.parse_args()
    if args.calibrate:
        calibration(args.calibrate)
    unittest.main(argv=[sys.argv[0]])
