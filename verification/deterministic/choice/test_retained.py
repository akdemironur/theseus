"""Data-only controls. Supply the same six input roots as retained.py."""
import argparse
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import retained as r


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = r.check(**ARGS)
        cls.reset = ARGS["recall"] / "Reset-01"

    def corrupt(self, path, before, after, message):
        read = Path.read_bytes
        raw = read(path)
        self.assertIn(before, raw)
        edited = raw.replace(before, after, 1)
        with patch.object(Path, "read_bytes", lambda p: edited if p == path else read(p)):
            with self.assertRaisesRegex(ValueError, message):
                r.check(**ARGS)

    def test_public_paths(self):
        """Model unwrapped invocation and the direct consumer of the exported DAG."""
        if ARGS["nodes"]:
            public = self.report
        else:
            prior = ARGS["prior"]
            recall = ARGS["recall"]
            nodes = prior / "checked"
            args = dict(ARGS, nodes=nodes, lean_path=self.report["choices"]["leanPath"])
            listed = Path.iterdir
            read = Path.read_bytes

            def inventory(p):
                if p == recall:
                    return iter(p / f for f in ("MeasuredRecall.olean", "Count-01", "Reset-01"))
                return listed(p)

            def inputs(p):
                raw = read(p)
                if p.parent.parent == recall and p.name == "inputs.json":
                    return raw.replace(str(prior).encode(), str(nodes).encode())
                return raw

            with patch.object(Path, "iterdir", inventory), patch.object(Path, "read_bytes", inputs):
                public = r.check(**args)
                with self.assertRaisesRegex(ValueError, "supply the original probe"):
                    r.check(**dict(args, lean_path=None))
                with self.assertRaisesRegex(ValueError, "unexpected public job file"):
                    with patch.object(Path, "iterdir", lambda p: listed(p) if p != recall else iter([p / "extra"])):
                        r.check(**args)

        self.assertFalse(public["setup"]["buildsMeasured"])
        self.assertEqual(public["prior"]["export"], self.report["prior"]["export"])
        for name in ("Count", "Reset"):
            case = public["cases"][name]
            self.assertIsNone(case["retained"]["outer"])
            self.assertEqual(case["resolveMinusRetained"], self.report["cases"][name]["resolveMinusRetained"])

    def test_comparison(self):
        self.assertFalse(self.report["savingsCredit"])
        for name, helpers, attempts in [("Count", 0, 6), ("Reset", 1, 2)]:
            row = self.report["cases"][name]
            self.assertEqual(row["retainedHelperCount"], helpers)
            self.assertEqual(row["resolveMinusRetained"]["candidateVisits"], attempts)
            self.assertEqual(row["reuseMinusRetained"]["candidateVisits"], 0)
            for cmd in row["retained"]["commands"]:
                costs = cmd["costs"]
                self.assertEqual(costs["elaboration"] + costs["checking"], costs["raw"])
                self.assertEqual(costs["search"], 0)

    def test_source_and_controls(self):
        self.corrupt(self.reset / "MeasuredReset.lean", b"Pair.editB", b"Pair.b", "consumer difference")
        self.corrupt(self.reset / "CheckReset.lean", b"checkPass", b"checkMiss", "dependency audit")
        self.corrupt(self.reset / "NegativeReset.lean", b"../reset", b"reset", "negative controls")
        self.corrupt(self.reset / "invalid.dag.json", b"anon", b"xxxx", "invalid control")
        self.corrupt(self.reset / "controls.json", b'"status": 0', b'"status": 1', "invocation")
        self.corrupt(self.reset / "replay.log", b"NegativeReset", b"CheckReset", "extra replay")

    def test_provenance(self):
        prior = ARGS["prior"]
        self.corrupt((ARGS["nodes"] or prior / "checked") / "reset.stdout", b"let.value", b"let.body", "selection")
        self.corrupt(prior / "ReceiptReset/ReceiptReset.olean", b"olean", b"other", "prior summary")
        self.corrupt(ARGS["codec"] / r.CODEC_OBJ, b"olean", b"other", "source pins")
        self.corrupt(self.reset / "reset.dag.json", b"Nested", b"Reset", "extracted prior")
        self.corrupt(self.reset / "inputs.json", b"ProofRecall", b"Other", "consumer inputs")

    def test_clock_and_helpers(self):
        log = r.text(self.reset / "consumer.log")
        first, rest = log.split("\n", 1)
        for edit in ("omit", "order", "charge", "label", "boundary", "status"):
            row = json.loads(first)
            seq = row["intervals"]
            if edit == "omit":
                seq.pop(4)
            elif edit == "order":
                seq[3]["start"] = seq[2]["start"]
            elif edit == "charge":
                row["checking"] -= 1
                row["elaboration"] += 1
            elif edit == "label":
                row["kernelLabels"].reverse()
            elif edit == "boundary":
                seq[-1]["start"] = seq[-2]["start"] + 1
            else:
                seq[2]["ok"] = 1
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                r.commands(json.dumps(row) + "\n" + rest, r.c.CASES[1], 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("choices", "recall", "prior", "codec", "live", "fresh"):
        parser.add_argument(key, type=r.c.canonical)
    parser.add_argument("--prefix", type=Path)
    parser.add_argument("--lean-path")
    parser.add_argument("--instrument-build", type=Path)
    parser.add_argument("--nodes", type=r.c.canonical)
    ARGS = vars(parser.parse_args())
    unittest.main(argv=[sys.argv[0]], verbosity=2)
