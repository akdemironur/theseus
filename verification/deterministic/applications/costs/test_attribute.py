"""Independent interval partition and attribution controls."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import json
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import attribute as a

MECHANICAL = {"adapter", "proof", "hint"}
EXCLUDED = {"setup", "generated", "audit"}


def validate(graph, result):
    rows = result["files"]
    selected = {f for f, d in graph["sources"].items()
                if f.endswith(".lean") and not f.startswith("generated/")
                and (d["expandedClosure"] or d["sharedClosure"])}
    a.require(set(rows) == selected, "coverage")
    states, conflicts = Counter(), Counter()
    for name, parts in rows.items():
        item, first, size = graph["sources"][name], 1, 0
        marked = item["kind"] == "generatedLean"
        for lo, hi, cost, state, choices in parts:
            a.require(first == lo <= hi and cost >= 0, "interval " + name)
            first, size = hi+1, size+cost
            if name in result["excludedInventory"]:
                a.require("inventory" not in choices, "stale claim")
            if "review" in choices:
                a.require(state == "assigned", "review priority")
                label = choices["review"]
            elif marked:
                a.require(state == "marked", "generated")
                label = None
            elif len(set(choices.values())) > 1:
                a.require(state == "disputed", "conflict")
                for policy, category in choices.items():
                    if category in MECHANICAL:
                        conflicts[policy] += cost
                label = None
            elif "views" in choices or "pair" in choices:
                a.require(state == "extension", "missing extension")
                label, = set(choices.values())
            else:
                a.require(state == ({"walk": "traversal", "inventory": "declaration"}[next(iter(choices))]
                                    if choices else "unknown"), "coarse policy")
                label = None
            states[state] += cost
            if label in MECHANICAL:
                states["M"] += cost
            if label and label not in EXCLUDED:
                states["U"] += cost
        a.require(first == item["lines"]+1 and size == item["tokens"], "file total")
    for group, short in (("authored", "U"), ("mechanical", "M")):
        a.require(result["assignedAndExtension"][group]["tokens"] == states.pop(short), "combined")
    a.require(dict(states) == {s: v["tokens"] for s, v in result["totals"].items()
                               if s != "externalTranslations"}, "state totals")
    a.require(conflicts == {s: v["mechanical"]["tokens"] for s, v in result["alternatives"].items()},
              "conflict policy")


class Categories(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graph = json.loads(a.checked(GRAPH, a.GRAPH))
        cls.r = json.loads(RESULT.read_bytes())

    def test_partition(self):
        validate(self.graph, self.r)
        self.assertEqual(sum(map(len, self.r["files"].values())), 6658)
        self.assertEqual(len(self.r["excludedInventory"]), 24)
        self.assertEqual(self.r["assignedAndExtension"]["mechanical"]["tokens"], 85954)
        self.assertEqual(self.r["assignedAndExtension"]["authored"]["tokens"], 120049)
        self.assertEqual(self.r["totals"]["unknown"]["tokens"], 988496)
        self.assertFalse(self.r["acceptance"])
        self.assertIsNone(self.r["fullAttribution"])

    def test_changed_input(self):
        name, = [p for p in self.r["excludedInventory"] if p.endswith("/ClientExit.lean")]
        bad = deepcopy(self.r)
        bad["files"][name][0][4]["inventory"] = "proof"
        with self.assertRaisesRegex(ValueError, "stale claim"):
            validate(self.graph, bad)

    def test_conflict(self):
        bad = deepcopy(self.r)
        row = next(s for s in bad["files"]["Theseus/Library/Queue/Calls.lean"] if s[3] == "disputed")
        row[3] = "extension"
        with self.assertRaisesRegex(ValueError, "conflict"):
            validate(self.graph, bad)

    def test_double_credit(self):
        bad = deepcopy(self.r)
        bad["assignedAndExtension"]["mechanical"]["tokens"] += 2658
        with self.assertRaisesRegex(ValueError, "combined"):
            validate(self.graph, bad)

    def test_priority(self):
        self.assertEqual(a.status(False, {"review": "domain", "inventory": "proof"}), "assigned")
        self.assertEqual(a.status(False, {"views": "domain", "inventory": "proof"}), "disputed")
        self.assertEqual(a.status(True, {"inventory": "proof"}), "marked")
        with self.assertRaisesRegex(ValueError, "marker"):
            a.status(True, {"review": "proof"})


if __name__ == "__main__":
    GRAPH, RESULT = [Path(p).resolve(strict=True) for p in sys.argv[1:3]]
    del sys.argv[1:3]
    unittest.main(verbosity=2)
