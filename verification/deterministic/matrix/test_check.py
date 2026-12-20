"""Fast controls on the frozen plan and representative malformed job lists."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as matrix


PLAN = matrix.load()
PANEL = matrix.read(matrix.PANEL)


def row(plan, name):
    return next(r for r in plan["rows"] if r["id"] == name)


class Policy(unittest.TestCase):
    def test_frozen(self):
        self.assertEqual(matrix.digest(matrix.PLAN), matrix.PIN)
        self.assertEqual(len(PLAN["rows"]), 75)
        self.assertEqual(len(PLAN["modes"]), 16)

    def test_missing_theorem_and_late_projection(self):
        for name, field, value, reason in (
            ("reuse", "kind", "experiment", "mandatory theorem"),
            ("record-change", "due", 12, "shared trial missing or late"),
            ("stress-live", "sizes", [1, 16], "stress-live sizes"),
            ("joint", "applications", ["drain", "partial"], "second use"),
            ("edit", "protocol", "single", "edit protocol"),
            ("diagnose", "controls", ["proof:orphan@queue"], "diagnose control"),
        ):
            plan = deepcopy(PLAN)
            row(plan, name)[field] = value
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, reason):
                matrix.validate(plan, PANEL)

    def test_holdout_has_no_content(self):
        plan = deepcopy(PLAN)
        plan["cases"]["new-loop-2"]["seed"] = 0
        with self.assertRaisesRegex(ValueError, "binding too early"):
            matrix.validate(plan, PANEL)
        plan = deepcopy(PLAN)
        row(plan, "public")["applications"][1] = "new-layout"
        with self.assertRaisesRegex(ValueError, "pre-freeze transfer"):
            matrix.validate(plan, PANEL)

    def test_altered_panel(self):
        panel = deepcopy(PANEL)
        panel["schedule"][2]["order"].reverse()
        with self.assertRaisesRegex(ValueError, "panel crossover"):
            matrix.validate(PLAN, panel)
        panel = deepcopy(PANEL)
        panel["limits"]["seconds"] += 1
        with self.assertRaisesRegex(ValueError, "paired budgets"):
            matrix.validate(PLAN, panel)

    def test_cumulative(self):
        seen = set()
        for phase in matrix.CHECKPOINTS:
            out = matrix.expand(PLAN, phase)
            now = {s["row"] for s in out["slots"]}
            self.assertTrue(seen < now)
            seen = now
            self.assertEqual(out["status"], "planned")
            if phase <= 11:
                self.assertFalse(any(s["cohort"] in matrix.HELD for s in out["slots"]))
            if phase == 11:
                self.assertTrue(set(PLAN["sharedTrial"]) <= seen)
                self.assertTrue(matrix.THEOREMS.keys() <= seen)
        self.assertEqual(seen, {r["id"] for r in PLAN["rows"]})


class Expansion(unittest.TestCase):
    def test_decision_keeps_all_comparisons(self):
        regular = matrix.expand(PLAN, 4)
        opted = matrix.expand(PLAN, 4, ["joint"])
        original = {s["slot"] for s in regular["slots"]}
        added = [s for s in opted["slots"] if s["slot"] not in original]
        self.assertEqual(len(added), 3 * 6 * 5 * 2)
        self.assertEqual(len(opted["slots"]), len(original) + len(added))
        for trial in range(1, 6):
            fresh = [s for s in added if s["case"] == "scan"
                     and s["trial"] == trial and s["output"] == "fresh"]
            arms = row(PLAN, "joint")["arms"]
            self.assertEqual([s["arm"] for s in fresh], arms if trial % 2 else arms[::-1])
        self.assertTrue(all(s["lane"] == "serial" for s in added))
        self.assertTrue(all(("proof:crossed-transition" in s["controls"]) ==
                            (s["case"] == "partial") for s in added))
        for invalid in (["reuse"], ["joint", "joint"], ["overlap"]):
            with self.assertRaises(ValueError):
                matrix.expand(PLAN, 4, invalid)

    def test_arms_are_matched(self):
        slots = matrix.expand(PLAN)["slots"]
        self.assertEqual(len(slots), 890)
        self.assertEqual(len(slots), len({s["slot"] for s in slots}))
        for name in ("impact", "noise", "edit", "reuse"):
            jobs = [s for s in slots if s["row"] == name]
            self.assertTrue(all(s["lane"] == "serial" for s in jobs))
            for app in row(PLAN, name)["applications"]:
                for trial in range(1, 6):
                    for output in ("fresh", "repeat"):
                        arms = [s["arm"] for s in jobs if s["case"] == app
                                and s["trial"] == trial and s["output"] == output]
                        expected = row(PLAN, name)["arms"]
                        self.assertEqual(arms, expected if trial % 2 else expected[::-1])

    def test_exact_jobs(self):
        expected = matrix.expand(PLAN, 2)
        matrix.reconcile(expected, deepcopy(expected))
        for field, value in (("input", "specification-only"), ("lane", "serial"),
                             ("policy", ""), ("controls", []), ("replay", []),
                             ("trial", True), ("output", "repeat"), ("cohort", "transfer")):
            changed = deepcopy(expected)
            changed["slots"][1][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "slot 1"):
                matrix.reconcile(expected, changed)

    def test_duplicate_omission_and_forged_status(self):
        expected = matrix.expand(PLAN, 2)
        changed = deepcopy(expected)
        changed["slots"][-1] = changed["slots"][0]
        with self.assertRaisesRegex(ValueError, "slot"):
            matrix.reconcile(expected, changed)
        changed["slots"].pop()
        with self.assertRaisesRegex(ValueError, "denominator"):
            matrix.reconcile(expected, changed)
        changed = dict(expected, status="passed")
        with self.assertRaisesRegex(ValueError, "status"):
            matrix.reconcile(expected, changed)


if __name__ == "__main__":
    unittest.main()
