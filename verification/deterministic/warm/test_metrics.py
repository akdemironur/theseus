"""Synthetic warm-log controls. Requires only the Python standard library."""
import json
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import patch

MODULE = str(Path(__file__).resolve().with_name("metrics.py"))
read = runpy.run_path(MODULE)["read"]


def command(root, start, phases, helpers):
    def mark(phase, lo, hi):
        return dict(phase=phase, ok=True, start=start + lo, stop=start + hi)
    names = [root + f"._proof_{i+1}" for i in range(helpers)] + [root]
    marks = [mark(kind, i*5+2, i*5+5) for i, kind in enumerate(phases + ["checking"]*helpers)]
    marks += [mark("expression", 1, 60), mark("checking", 64, 74), mark("install", 62, 78)]
    costs = {k: 3*phases.count(k) for k in ("setup", "dependency", "search", "validation", "replay")}
    checking = 10 + 3*helpers
    return json.dumps(dict(schema="theseus.command-cost/2", name=root, start=start, stop=start+80,
        ok=True, split=True, intervals=marks, raw=80, checking=checking, **costs,
        kernelLabels=[f"typechecking declarations [{n}]" for n in names],
        elaboration=80 - checking - costs["search"]))


def sample(case, arm, second=200):
    count = case == "Count"
    parent = "Count.Replay.exchanged" if count else "OwnerReset.Replay.exchanged"
    getter = "Observers.retainedA" if count else "Observers.retainedB"
    lines = []
    if arm == "direct":
        rules = (["Count.Cursor.test", "Count.Readable.compare", "Count.Cursor.advance"] * 2 if count
                 else ["OwnerReset.Replace.dropSaved", "OwnerReset.Nested.enter"])
        lines.append(json.dumps(dict(schema="theseus.choices/1", attempts=rules, ordinals=[1,2] if count else [1])))
        p, g, n = ["dependency", "search", "validation"], [], 5
    else:
        g = ["replay", "validation"]
        p, n = g * 2, 1
    for root, first, phases, helpers in [(parent, 100, p, 0 if count else n), (getter, second, g, 0)]:
        lines.extend([command(root, first, phases, helpers),
                      f"'{root}' depends on axioms: [propext, Classical.choice, Quot.sound]"])
    return lines


class MetricsTests(unittest.TestCase):
    def test_checked_pairs(self):
        for case in ("Count", "Reset"):
            for arm in ("direct", "subproof"):
                lines = sample(case, arm)
                result = read(case, arm, lines)
                self.assertEqual(result, json.loads(json.dumps(result)))
                self.assertEqual(set(result), {"parent", "getter", "visits", "totals"})
                direct = arm == "direct"
                self.assertEqual(result["visits"], (6 if case == "Count" else 2) if direct else 0)
                helpers = 0 if case == "Count" else (5 if direct else 1)
                self.assertEqual(result["totals"], dict(setup=0, dependency=3 if direct else 0,
                    raw=160, checking=20+helpers*3, elaboration=140-helpers*3-(3 if direct else 0),
                    search=3 if direct else 0, replay=0 if direct else 9, validation=3 if direct else 9))
                for role, row in zip(("parent", "getter"), map(json.loads, lines[-4::2]), strict=True):
                    self.assertEqual(result[role]["intervals"], row["intervals"])
                if not direct:
                    self.assertEqual(result["parent"]["charges"],
                                     {k: dict(replay=3, validation=3) for k in ("receipt", "local")})

    def test_wrong_role_order_and_inventory(self):
        for arm in ("direct", "subproof"):
            lines = sample("Count", arm)
            for bad in ([], lines[:-1], lines[::-1], lines + [""], [None] + lines[1:],
                        lines[:-1] + [lines[-1].replace("propext","sorryAx")],
                        lines[:-1] + [lines[-1]+"\nwarning"], sample("Count", arm, second=179)):
                with self.assertRaises(ValueError):
                    read("Count", arm, bad)
            for bad_case, bad_arm in [("Reset", arm), ("count", arm), ("Count", "observer"),
                                      ("Count", "subproof" if arm == "direct" else "direct")]:
                with self.assertRaises(ValueError):
                    read(bad_case, bad_arm, lines)

    def test_search_policy(self):
        lines = sample("Count", "direct")
        t = json.loads(lines[0])
        for bad in [dict(ordinals=[1,1]), dict(ordinals=[True,2]), dict(attempts=t["attempts"][:-1]),
                    dict(attempts=t["attempts"][::-1])]:
            with self.assertRaises(ValueError):
                read("Count", "direct", [json.dumps(t | bad), *lines[1:]])

    def test_markers_and_charges(self):
        for arm in ("direct", "subproof"):
            for index in (-4, -2):
                lines = sample("Reset", arm)
                head = json.loads(lines[index])
                altered = [head | change for change in [
                    dict(name="elsewhere"), dict(ok=1), dict(split=False), dict(kernelLabels=[]),
                    dict(checking=head["checking"]-1, elaboration=head["elaboration"]+1),
                    dict(replay=float(head["replay"])), dict(intervals=None), dict(unknown=0)]]
                for i in range(len(head["intervals"])):
                    bad = json.loads(lines[index])
                    bad["intervals"][i]["ok"] = False
                    altered.append(bad)
                for raw in [*map(json.dumps, altered), '{"ok":true,' + lines[index][1:]]:
                    changed = lines.copy()
                    changed[index] = raw
                    with self.assertRaises(ValueError):
                        read("Reset", arm, changed)

    def test_tape_and_node(self):
        for field in ("replay", "validation", "overlap", "omission", "helper"):
            lines = sample("Reset", "subproof")
            raw = json.loads(lines[0])
            seq = raw["intervals"]
            if field == "overlap":
                seq[2].update(start=108, stop=111)
            elif field == "omission":
                del seq[:2]
                raw.update(replay=3, validation=3)
            elif field == "helper":
                seq[4].update(start=117, stop=120)
            else:
                raw[field] -= 3
            with self.assertRaises(ValueError):
                read("Reset", "subproof", [json.dumps(raw), *lines[1:]])

    def test_no_check_import_collision(self):
        sentinel = object()
        before = sys.path.copy()
        with patch.dict(sys.modules, {"check": sentinel, "retained": sentinel}):
            runpy.run_path(MODULE)["read"]("Count", "subproof", sample("Count", "subproof"))
            self.assertIs(sys.modules["check"], sentinel)
            self.assertEqual(sys.path, before)


if __name__ == "__main__":
    unittest.main()
