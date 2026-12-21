"""Static reader controls only. Never launches a proof job."""
import json
from pathlib import Path
import runpy
import unittest

count = runpy.run_path(str(Path(__file__).with_name("count.py")))
inputs = count["load"]()
pins, blocks, cats, text, meter, _ = inputs
matrix = json.loads((count["ROOT"] / count["PLAN"]).read_text())
row, = [x for x in matrix["rows"] if x["id"] == "substitution"]


class TestSubstitution(unittest.TestCase):
    def test_overlap(self):
        report = count["report"](inputs)
        self.assertFalse(report["acceptance"])
        self.assertIsNone(report["independentRouteCosts"])
        for kind in ("mechanical", "authored", "total"):
            for field in ("lines", "tokens"):
                for order, steps in report["providers"].items():
                    self.assertEqual(sum(steps[p][kind][field] for p in order),
                                     report["active"][kind][field])
                for key, data in report["scopes"].items():
                    cost = data["cost"][kind][field]
                    self.assertEqual(data["equalCost"], key != "D")
                    self.assertEqual(sum(part[kind][field] for part in data["layers"].values()), cost)
                    for first, last in [("step", "extraRefuse"), ("refuse", "extraStep")]:
                        self.assertEqual(data[first][kind][field] + data[last][kind][field], cost)
                self.assertEqual(report["active"][kind][field] +
                                 sum(x.get(kind, {}).get(field, 0) for x in report["extra"].values()),
                                 report["whole"][kind][field])

    def test_mismatch(self):
        for mod, before in [("EqualLink", "4 7"), ("AccumulatorAlternativeLink", "plan 5 :="),
                            ("EqualWitness", "Pair.equalStep"), ("EqualBindings", "stepA.main.fn"),
                            ("EqualLink", "twoChecked.link"), ("EqualAudit", "Single.leave"),
                            *(("EqualResults", name) for name in ("stronger", "weaker", "stale",
                              "costDrift", "moved", "incompatible"))]:
            modified = text[mod].replace(before, "changed")
            self.assertNotEqual(modified, text[mod])
            with self.subTest(mod=mod, before=before), self.assertRaises(ValueError):
                count["audit"]({**text, mod: modified}, row)
        for key in ("controls", "arms", "charge", "replay"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                count["audit"](text, {**row, key: row[key][1:]})

    def test_ranges(self):
        for before, after in [("10:C", "20:C"), ("19:C", "18:C"), ("C1", "C3"),
                              ("P:witness", "P:controls"), ("P:witness", "Zz:witness")]:
            modified = blocks["EqualWitness"].replace(before, after)
            self.assertNotEqual(modified, blocks["EqualWitness"])
            with self.subTest(after=after), self.assertRaises(ValueError):
                count["partition"]({**blocks, "EqualWitness": modified}, cats, text, meter)

    def test_imports(self):
        closure = count["closure"](text, "EqualLink")
        self.assertTrue({"Accumulator", "AccumulatorLifetime", "EqualProvider",
                          "AccumulatorClient", "EqualBindings"} <= closure)
        self.assertFalse({"AccumulatorResults", "AccumulatorMethods", "EqualWitness"} & closure)
        self.assertIn("AccumulatorResults", count["closure"](text, "EqualResults"))


if __name__ == "__main__":
    unittest.main()
