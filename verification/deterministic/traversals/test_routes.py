"""Read-only controls for the manual Plan and explicit constructor accounting."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import open_routes as r

c = r.c


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        pins, meter, _ = c.inputs()
        spans = c.partition(pins, meter)
        cls.queries = c.requests(spans, c.imports({s.path for s in spans}))
        cls.new = r.additions(pins)

    def test_denominators(self):
        report = r.report()
        self.assertEqual(set(report["roots"]), set(c.ARMS) | set(r.EXTRA))
        for names in report["roots"].values():
            self.assertEqual(len(names), 3)
        totals = report["costs"]
        for arm, pair in [("manual-plan", (15291, 17110)), ("constructor", (13944, 15763)),
                          ("separate", (11647, 13466)), ("joint", (11703, 13522))]:
            self.assertEqual(tuple(totals[arm][k]["tokens"] for k in ("mechanical", "authored")), pair)
        self.assertEqual(totals["manual-plan/imports"]["authored"]["tokens"], 24778)
        self.assertEqual(totals["constructor/imports"]["authored"]["tokens"], 23736)
        self.assertFalse(report["performanceCredit"] or report["releaseCredit"])

    def test_no_replacement(self):
        for arm in r.EXTRA:
            for op in c.OPS:
                task = r.scope(self.queries, self.new, arm, op)
                self.assertEqual(sum(x.component == "selector" for x in task), 1)
                self.assertTrue(all(x in self.new for x in task if x.component == "selector"))
                for which in ("cost", "ownership"):
                    key = f"hand-{which}/{op}"
                    lost = {x for x in self.queries[key] if x.component != "manual-" + which}
                    with self.assertRaisesRegex(ValueError, "multiplicity"):
                        r.scope(self.queries | {key: lost}, self.new, arm, op)

    def test_scope_drift(self):
        for arm, (name, digest, spans) in r.EXTRA.items():
            for pin, ranges, reason in [("0" * 64, spans, "changed route"),
                                        (digest, spans[:-1], "incomplete route")]:
                with patch.dict(r.EXTRA, {arm: (name, pin, ranges)}):
                    with self.assertRaisesRegex(ValueError, reason):
                        r.additions({})


if __name__ == "__main__":
    unittest.main(verbosity=2)
