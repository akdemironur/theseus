"""Exercise the public probe reader using in-memory corruptions of existing runs."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c


class ProbeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = c.check(ROOT, PREFIX, LEAN_PATH)
        cls.resolve = ROOT / "Reset-resolve-01"
        cls.reuse = ROOT / "Count-reuse-01"

    def reject(self, path, replacement, pattern):
        read = c.text
        self.assertNotEqual(read(path), replacement)
        with patch.object(c, "text", lambda p: replacement if p == path else read(p)):
            with self.assertRaisesRegex(ValueError, pattern):
                c.check(ROOT, PREFIX, LEAN_PATH)

    def test_resolver(self):
        for case in c.CASES:
            pair = self.report["cases"][case.name]
            delta = pair["resolveMinusReuse"]
            self.assertEqual(delta["candidateVisits"], 6 if case.name == "Count" else 2)
            self.assertFalse(self.report["savingsCredit"])
            self.assertGreater(delta["search"], 0)
            self.assertLess(delta["replay"], 0)
            for arm in c.ARMS:
                total = pair[arm]["costs"]
                self.assertGreater(total["validation"], 0)
                self.assertEqual(total["raw"], sum(total[k] for k in ["search", "checking", "elaboration"]))

    def test_resolver_trace(self):
        path = self.resolve / "consumer.log"
        first, rest = c.text(path).split("\n", 1)
        entry = c.parse(first)
        for changed in [dict(attempts=entry["attempts"][::-1]), dict(attempts=entry["attempts"][:1]),
                        dict(attempts=entry["attempts"] * 2), dict(ordinals=[0])]:
            with self.subTest(changed=changed):
                self.reject(path, json.dumps(entry | changed) + "\n" + rest, "choice order")
        reuse = self.reuse / "consumer.log"
        self.reject(reuse, first + "\n" + c.text(reuse), "unexpected command")

    def test_measurement(self):
        path = self.resolve / "consumer.log"
        lines = c.text(path).splitlines()
        def omit(raw):
            raw["intervals"].pop(3)
        def forged(raw):
            raw["checking"] += 1
            raw["elaboration"] -= 1
        def swap(raw):
            labels = raw["kernelLabels"]
            labels[0], labels[1] = labels[1], labels[0]
        def overlap(raw):
            events = raw["intervals"]
            events[3]["start"] = events[2]["start"]
        def outside(raw):
            events = raw["intervals"]
            events[-2]["start"] = events[-1]["start"] - 1
        for name, change in [
            ("missing helper", omit), ("wrong label order", swap),
            ("duplicate label", lambda r: r["kernelLabels"].append(r["kernelLabels"][0])),
            ("overlap", overlap), ("installation", outside), ("compensating totals", forged),
            ("failed interval", lambda r: r["intervals"][2].update(ok=False)),
            ("wrong phase", lambda r: r["intervals"][1].update(phase="validation")),
            ("integer status", lambda r: r.update(ok=1)),
            ("wrong root", lambda r: r.update(name="Count.Replay.exchanged")),
            ("failed split", lambda r: r.update(split=False)),
            ("empty expression", lambda r: r["intervals"][-3].update(stop=0)),
            ("inexact clock", lambda r: r.update(stop=float(r["stop"]))),
        ]:
            row = c.parse(lines[1])
            change(row)
            with self.subTest(name=name), self.assertRaises(ValueError):
                c.records("\n".join([lines[0], json.dumps(row), *lines[2:]]), c.CASES[1], "resolve")

    def test_roots_and_replay(self):
        path = self.reuse / "consumer.log"
        lines = c.text(path).splitlines()
        for changed in [lines[2:] + lines[:2], lines[:-1],
                        [*lines[:-1], lines[-1].replace("propext", "sorryAx")]]:
            self.reject(path, "\n".join(changed), "axiom")
        path = self.reuse / "replay.log"
        lines = c.text(path).splitlines()
        for changed in [lines[:1], [*lines, *lines], lines[::-1]]:
            self.reject(path, "\n".join(changed), "acknowledgements")
        self.reject(self.resolve / "audit.err", "failed", "stderr")
        self.reject(self.resolve / "audit.log", "unexpected warning", "diagnostics")

    def test_arguments_and_path(self):
        for stage in c.STAGES:
            path = self.reuse / (stage + ".json")
            row = c.read(path)
            for change in [dict(path=row["path"] + ":."), dict(status=False), dict(threads="2"),
                           dict(cmd=row["cmd"][:-1]), dict(elapsedNs=-1)]:
                with self.subTest(stage=stage, field=next(iter(change))):
                    self.reject(path, json.dumps(row | change), "invocation|duration")
        with self.assertRaises(ValueError):
            c.check(ROOT, PREFIX, self.report["leanPath"] + ":.")

    def test_summary_and_pins(self):
        path = self.reuse / "checked.json"
        row = c.read(path)
        self.reject(path, json.dumps(row | dict(savingsCredit=True)), "summary")
        self.reject(path, json.dumps(row | dict(candidates=1)), "summary")
        self.reject(self.reuse / "inputs.json", "{}", "partial pins")
        with self.assertRaises(ValueError):
            c.parse('{"status": 1, "status": 0}')
        changed = deepcopy(self.report)
        changed["cases"]["Count"]["resolve"]["artifacts"]["MeasuredCount.olean"] = "0" * 64
        with self.assertRaises(ValueError):
            c.same(changed, self.report, "changed evidence")

    def test_source(self):
        path = self.reuse / "MeasuredCount.lean"
        for old, new in [("retainedA", "retainedB"), ("load_file%", "resolve_file%"),
                         ("Pair.editA", "Pair.a"), ("[1, 2]", "[1, 1]"),
                         ("current accepted", "current another")]:
            with self.subTest(old=old):
                self.reject(path, c.text(path).replace(old, new), ".")
        self.reject(self.reuse / "count.json", c.text(c.SRC / "reset.json"), "stale receipt")
        old_digest = c.digest
        audit = self.resolve / "CheckReset.lean"
        with patch.object(c, "digest", lambda p: "0" * 64 if p == audit else old_digest(p)):
            with self.assertRaisesRegex(ValueError, "application audit"):
                c.check(ROOT, PREFIX, LEAN_PATH)

    def test_outer(self):
        if self.report["cases"]["Reset"]["resolve"]["outer"] is None:
            self.skipTest("no wrapper records")
        path = self.resolve.with_suffix(".time")
        self.reject(path, c.text(path).replace("Exit status: 0", "Exit status: 1"), "outer process failed")
        self.reject(path, c.text(path).replace("Reset resolve", "Reset reuse"), "outer command")
        stage = self.resolve / "audit.json"
        self.reject(stage, json.dumps(c.read(stage) | dict(elapsedNs=239_999_999_999)), "child timing")

    def test_portable_inventory(self):
        # Only the in-memory directory listing changes. The originals remain
        # readable in place. No copying or moving proof objects is needed.
        entries = list(ROOT.iterdir())
        trials = [p for p in entries if p.is_dir() or p.name == "Measured.olean"]
        original = Path.iterdir
        def visible(p):
            return iter(trials) if p == ROOT else original(p)
        with patch.object(Path, "iterdir", visible):
            result = c.check(ROOT, PREFIX, self.report["leanPath"])
            self.assertEqual(result["setup"], dict(measured=None, commandCost=None))
            for name, case in result["cases"].items():
                self.assertIsNone(case["resolve"]["outer"])
                self.assertEqual(case["resolveMinusReuse"], self.report["cases"][name]["resolveMinusReuse"])
            for extra in ["Reset-resolve-01.out", "Stale.olean"]:
                trials.append(ROOT / extra)
                with self.assertRaisesRegex(ValueError, "unexpected evidence inventory"):
                    c.check(ROOT, PREFIX, self.report["leanPath"])
                trials.pop()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--prefix", type=Path)
    parser.add_argument("--lean-path")
    args = parser.parse_args()
    ROOT, PREFIX, LEAN_PATH = c.canonical(args.folder), args.prefix, args.lean_path
    unittest.main(argv=[sys.argv[0]], verbosity=2)
