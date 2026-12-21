"""Check partitions, source coverage, historical charges and the public union."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import spans as s


class Prices(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows, cls.anchors, cls.maps, cls.meter = s.load()
        cls.files, cls.data = s.expand(cls.rows, cls.maps, cls.meter)
        cls.report = s.report(cls.rows, cls.anchors, cls.maps, cls.meter)

    def test_scopes(self):
        r = self.report
        self.assertEqual((r["files"], r["spans"], r["anchors"], r["directFiles"]), (147, 1303, 182, 86))
        self.assertEqual(r["evidenceFiles"]["total"]["tokens"], 50946)
        self.assertEqual(r["native"]["combined"], dict(lines=706, tokens=4486))
        self.assertEqual(len(r["native"]["files"]), 30)
        self.assertEqual([t["evidenceFiles"]["total"]["tokens"] for t in r["tasks"].values()],
                         [1205, 2218, 6815, 2055, 6683, 1868, 3084, 4208, 5521, 10321, 9374])
        self.assertIsNone(r["fullCost"])
        self.assertFalse(r["acceptance"])

    def test_independent_union(self):
        # Recount full files once, without using any task memberships.
        raw = self.report["combined"]
        lines = tokens = 0
        for rel in self.files:
            text = (s.ROOT / rel).read_text()
            lines += len(text.splitlines())
            tokens += len(self.meter["WORD"].findall(self.meter["strip_comments"](text, ".lean")))
        self.assertEqual(raw["total"], dict(lines=lines, tokens=tokens))
        for unit in ("tokens", "lines"):
            def cost(*groups):
                return sum(raw[g][unit] for g in groups)
            self.assertEqual(cost("proof", "adapter", "hint"), cost("mechanical"))
            self.assertEqual(cost("setup", "audit", "authored"), cost("handwritten"))
            self.assertEqual(cost("generated", "handwritten"), cost("total"))
            for order in self.report["marginal"].values():
                for category in raw:
                    self.assertEqual(sum(t.get(category, {}).get(unit, 0) for t in order.values()),
                                     cost(category))
            self.assertGreater(sum(r["union"]["total"][unit] for r in self.report["tasks"].values()),
                               cost("total"))

    def test_mutations(self):
        for i, change, reason in [(0, 2, "partition"), (0, True, "partition"), (1, 0, "partition"),
                                  (2, "user", "category"), (2, "generated", "generated"),
                                  (3, [], "ownership"), (3, ["fifo"], "ownership"),
                                  (4, ["lean"], "tags")]:
            with self.subTest(change=change):
                maps = deepcopy(self.maps)
                item = next(iter(maps["invoke"]["files"].values()))
                item["rows"][0][i] = change
                with self.assertRaisesRegex(ValueError, reason):
                    s.expand(self.rows, maps, self.meter)
        for key, reason in [("sha256", "pin"), ("rows", "uncovered")]:
            maps = deepcopy(self.maps)
            next(iter(maps["invoke"]["files"].values()))[key] = []
            with self.assertRaisesRegex(ValueError, reason):
                s.expand(self.rows, maps, self.meter)

    def test_missing_anchor_and_wrong_side_charge(self):
        key = "Theseus/Applications/Seek/SelectedAt.lean", 36
        cat, owners, tags, tokens = self.data[key]
        self.assertEqual(cat, "adapter")
        with self.assertRaisesRegex(ValueError, "side charge"):
            s.coverage(self.anchors, {**self.data, key: ("proof", owners, tags, tokens)})
        bad = deepcopy(self.anchors)
        bad["award"]["invented.lean#missing"] = 1
        with self.assertRaisesRegex(ValueError, "missed anchor"):
            s.coverage(bad, self.data)

    def test_reclassification(self):
        task = self.report["tasks"]["combined"]
        orig = self.report["combined"]
        wrong = deepcopy(orig)
        wrong["authored"]["tokens"] -= 1
        self.assertGreater(task["union"]["handwritten"]["tokens"], task["evidenceFiles"]["total"]["tokens"])
        with self.assertRaisesRegex(ValueError, "aggregate meter mismatch"):
            s.reconcile(self.meter, self.files, self.maps,
                        {k: t["union"] for k, t in self.report["tasks"].items()}, wrong)


if __name__ == "__main__":
    unittest.main()
