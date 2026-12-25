"""Run this reader against the three trace files and small inert mutations."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import count as c


class Review(unittest.TestCase):
    def test_scopes(self):
        saved = c.report(LOGS)
        scopes = saved["overlappingViews"]
        for scope, expected in [("manualPair", (160, 136, 1408)), ("inferredPair", (18, 15, 129)),
                                ("inference", (633, 506, 7296)), ("sharedBase", (990, 823, 12210))]:
            self.assertEqual(tuple(scopes[scope]["whole"].values()), expected)
        self.assertEqual(scopes["inferredPair"]["commands"], dict(lines=6, active=6, tokens=80))
        for name, lines in [("CountEqual", 63), ("LowerBound", 97)]:
            file = saved["files"][name]
            self.assertEqual(file["whole"]["lines"], lines)
            self.assertEqual(file["parts"]["script"]["lines"], 27)
            self.assertEqual(file["withinScript"]["lines"], 2)
        generated = saved["generated"]
        self.assertEqual(generated["Automatic"]["emitted"]["tokens"], 1461)
        self.assertEqual(generated["OtherLoops"]["emitted"]["tokens"], 1763)
        self.assertEqual(generated["ThreePaths"]["emitted"]["tokens"], 766)
        self.assertEqual(saved["traceOmits"], ["selected", "allowed", "objective", "spec"])

    def test_coverage(self):
        raw = c.read(c.ROOT / c.PATHS["CountEqual"])
        for mutated in (raw.replace(b"countLoop", b"otherLoop"), raw + b"\n"):
            with self.assertRaisesRegex(ValueError, "changed input"):
                c.source("CountEqual", mutated)
        for k, row in [("overlap", [(41, 41)]), ("gap", [(34, 59)])]:
            spans = deepcopy(c.MANUAL["CountEqual"])
            spans["script" if k == "gap" else "extra"] = row
            with patch.dict(c.MANUAL, {"CountEqual": spans}), self.assertRaisesRegex(ValueError, "overlap|uncovered"):
                c.source("CountEqual", raw)

    def test_trace(self):
        raw = c.read(LOGS["Automatic"])
        with self.assertRaisesRegex(ValueError, "changed input"):
            c.generated("Automatic", raw.replace(b"omega", b"other"))
        for changed in (raw + raw, raw.replace(b"Demo.Auto.Count.", b"Demo.Auto.Lower."),
                        raw.replace(b"[Theseus.scalar.infer] ", b"", 1),
                        raw.replace(b"maxHeartbeats 4000000", b"maxHeartbeats 4000001")):
            with patch.dict(c.TRACES, {"Automatic": sha256(changed).hexdigest()}), self.assertRaises(ValueError):
                c.generated("Automatic", changed)
        with self.assertRaisesRegex(ValueError, "trace set"):
            c.report(dict(LOGS, Unexpected=LOGS["OtherLoops"]))

    def test_direct_and_nested_counts(self):
        rows = c.report(LOGS)["files"]
        for module in (*c.AUTO, *c.MANUAL):
            self.assertEqual(c.total(rows[module]["parts"].values())["tokens"], rows[module]["whole"]["tokens"])
        for module in c.AUTO:
            for name, split in rows[module]["withinCommands"].items():
                self.assertEqual(c.total(split.values())["tokens"], rows[module]["parts"][name]["tokens"])


if __name__ == "__main__":
    LOGS = dict(Automatic=Path(sys.argv.pop(1)), OtherLoops=Path(sys.argv.pop(1)),
                ThreePaths=Path(sys.argv.pop(1)))
    unittest.main()
