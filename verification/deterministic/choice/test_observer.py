"""Read-only controls using the same arguments as check_observer.py."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_observer as review


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = review.check(**ARGS)
        cls.public = dict(ARGS, lean_path=cls.report["leanPath"])

    def corrupt(self, name, before, after, reason, arm="subproof", repin=True):
        # Change a single artifact in memory. Recompute its local manifest
        # entry to exercise checks independent of that manifest.
        folder = ARGS[arm].absolute()
        target = folder / name
        original = Path.read_bytes
        data = original(target)
        self.assertIn(before, data)
        new = data.replace(before, after, 1)
        overlay = {target: new}
        if repin:
            pins = review.read(folder / "pins.json")
            pins[name] = sha256(new).hexdigest()
            overlay[folder / "pins.json"] = json.dumps(pins).encode()
        with patch.object(Path, "read_bytes", lambda p: overlay[p] if p in overlay else original(p)):
            with self.assertRaisesRegex(ValueError, reason):
                review.check(**self.public)

    def test_pairing(self):
        public = review.check(**self.public)
        self.assertEqual(public, dict(self.report, outer=None))
        self.assertFalse(public["savingsCredit"])
        for case in review.c.CASES:
            count = len(case.ordinals) * len(case.rules)
            for arm, job in public["jobs"].items():
                row = job["cases"][case.name]
                self.assertEqual(row["candidates"], count if arm == "declaration" else 0)
                self.assertEqual([cmd["name"] for cmd in row["commands"]], case.roots())
                self.assertEqual(len(row["commands"][0]["kernel"]),
                                 1 + (int(case.side == "B") if arm == "subproof" else case.helpers))
                self.assertGreater(row["commands"][1]["costs"]["replay"], 0)
                costs = row["costs"]
                self.assertEqual(costs["elaboration"] + costs["checking"] + costs["search"], costs["raw"])

    def test_sources(self):
        self.corrupt("MeasuredReset.lean", b"GetterData", b"MeasuredRecall", "subproof imports")
        self.corrupt("MeasuredCount.lean", b"editedFieldA", b"editedFieldB", "choice difference", "choices")
        self.corrupt("MeasuredReset.lean", b"dropSaved", b"dropOld", "consumer difference")
        self.corrupt("CheckCount.lean", b"checkPass", b"ignore", "application audit")
        self.corrupt("GetterAudit.lean", b"rejectA", b"rejectC", "controls")

    def test_proof_inputs(self):
        export, original = ARGS["export"].absolute(), Path.read_bytes
        for before, after, reason in [(b"carryB", b"carryA", "producer attribution"),
                                      (b"loadB", b"loadA", "unreviewed observer proof")]:
            data = original(export).replace(before, after)
            with patch.object(Path, "read_bytes", lambda p: data if p == export else original(p)):
                with self.assertRaisesRegex(ValueError, reason):
                    review.inputs(export, ARGS["nodes"])
        self.corrupt("getterA.dag.json", b"anon", b"bbbb", "producer mismatch", "declaration")
        self.corrupt("getterB.dag.json", b"lift", b"left", "producer mismatch")
        self.corrupt("reset.dag.json", b"Nested", b"nested", "changed prior")
        self.corrupt("count.json", b"ordinals", b"ordinal", "changed choice")
        with self.assertRaisesRegex(ValueError, "repeated arm"):
            review.check(**dict(self.public, choices=ARGS["declaration"]))

    def test_jobs(self):
        self.corrupt("MeasuredCount.json", b'"threads": "1"', b'"threads": "2"', "invocation")
        self.corrupt("MeasuredReset.log", b"dropSaved", b"dropOld", "candidate trace", "declaration")
        self.corrupt("GetterAudit.log", b"rejectB", b"rejectA", "audit diagnostics")
        self.corrupt("replay.log", b"CheckCount", b"CheckReset", "replay")
        self.corrupt("CheckCount.olean", b"olean", b"other", "changed job inventory", repin=False)

    def test_spans(self):
        log = review.text(ARGS["subproof"] / "MeasuredReset.log")
        for mode in ("helper", "label", "role", "order", "charge", "overlap", "failed"):
            parts = log.splitlines()
            parent, observer = map(json.loads, parts[::2])
            if mode == "helper":
                parent["intervals"].pop(4)
            elif mode == "label":
                parent["kernelLabels"].reverse()
            elif mode == "role":
                observer["intervals"][0]["phase"] = "search"
            elif mode == "order":
                parent["intervals"][2]["start"] = parent["intervals"][0]["start"]
            elif mode == "charge":
                observer["replay"] -= 1
            elif mode == "overlap":
                delta = observer["start"] - parent["stop"] + 1
                for span in [observer, *observer["intervals"]]:
                    span["start"] -= delta
                    span["stop"] -= delta
            else:
                observer["intervals"][1]["ok"] = 1
            parts[::2] = map(json.dumps, (parent, observer))
            with self.subTest(mode=mode), self.assertRaises(ValueError):
                review.commands("\n".join(parts), review.c.CASES[1], "subproof")


if __name__ == "__main__":
    ARGS = vars(review.parser().parse_args())
    unittest.main(argv=[sys.argv[0]], verbosity=2)
