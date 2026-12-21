"""Small lexical controls over the public, pinned traversal sources."""
from dataclasses import replace
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import count as c


class Traversals(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pins, meter, _ = c.inputs()
        cls.meter = meter
        cls.spans = c.partition(cls.pins, meter)
        cls.graph = c.imports({s.path for s in cls.spans})
        cls.result = c.report()

    def test_lexer(self):
        sample = 'foo_1 γ /- drop /- x -/ y -/ := "-- hi" -- hidden\n\nβ₂ * 10\n'
        clean = self.meter["strip_comments"](sample, ".lean")
        self.assertEqual(len(clean.splitlines()), 3)
        self.assertEqual(self.meter["WORD"].findall(clean),
                         ["foo_1", "γ", ":", "=", '"', "-", "-", "hi", '"', "β₂", "*", "10"])
        with self.assertRaisesRegex(ValueError, "unterminated"):
            self.meter["strip_comments"]("x /- y", ".lean")

    def test_conflicting_or_stale_source(self):
        span = next(s for s in self.spans if s.component == "manual-stop")
        with self.assertRaisesRegex(ValueError, "conflicting"):
            c.measure(self.meter, self.pins, {"inventory": {span, replace(span, category="spec")}}, {})
        stale = self.pins | {span.path: "0" * 64}
        with self.assertRaisesRegex(ValueError, "stale cost input"):
            c.measure(self.meter, stale, {"inventory": {span}}, {})

    def test_disabled_pass(self):
        slipped = {replace(s, arms="split") if s.component == "manual-cost" else s for s in self.spans}
        with self.assertRaisesRegex(ValueError, "ablation"):
            c.requests(slipped, self.graph)

    def test_deduplication(self):
        requests = c.requests(self.spans, self.graph)
        for arm in c.ARMS:
            full = requests[arm]
            drain = requests[arm + "/drain"]
            partial = requests[arm + "/partial"]
            self.assertTrue(any(s.component == "exchange" for s in drain & partial))
            self.assertTrue(all(s.arms != "-" for s in full))
            self.assertEqual(sum(s.component == "manual-stop" for s in full), int(arm == "hand-ownership"))
            self.assertFalse(any(s.path.endswith("JointAudit.lean") for s in requests[arm + "/imports"]))
        self.assertEqual(requests["joint/imports"], requests["separate/imports"])
        self.assertLess(requests["joint"], requests["joint/files"])

    def test_reconciliation(self):
        costs = self.result["costs"]
        for key, expected in {"joint": (11703, 13522), "separate": (11647, 13466),
                              "hand-cost": (12673, 14492), "hand-ownership": (12995, 14814),
                              "physical": (15799, 17291)}.items():
            row = costs[key]
            self.assertEqual(tuple(row[name]["tokens"] for name in ("mechanical", "authored")), expected)
        self.assertEqual(costs["joint/files"], costs["hand-cost/files"])
        self.assertEqual(costs["joint/imports"]["generated"], costs["supplement/native"]["generated"])
        self.assertEqual(self.result["retainedSearch"]["costs"]["mechanical"], dict(lines=29, tokens=318))
        for unit in ("lines", "tokens"):
            self.assertEqual(costs["inventory"]["authored"][unit],
                             costs["applications"]["authored"][unit] + costs["supplement"]["authored"][unit])


if __name__ == "__main__":
    unittest.main(verbosity=2)
