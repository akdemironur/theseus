"""Mutation tests use only the new static source reader and public source text."""
import json
from pathlib import Path
import runpy
import unittest

c = runpy.run_path(str(Path(__file__).with_name("count.py")))
result = c["report"]()
maps = json.loads(c["checked"](c["MAP"]))
raw = {c["path"](family, mod): c["checked"](c["path"](family, mod)).decode()
       for family, table in maps.items() for mod in table}
lines = {k: v.splitlines() for k, v in raw.items()}


class Reader(unittest.TestCase):
    def check_pair(self, pair, cat=None):
        def count(label, field):
            v = pair[label]
            return (v if cat is None else v[cat])[field]
        for field in ("tokens", "lines"):
            total = count("union", field)
            for left, right in (("first", "thenSecond"), ("second", "thenFirst")):
                self.assertEqual(total, count(left, field) + count(right, field))
            self.assertEqual(total + count("overlap", field), count("first", field) + count("second", field))

    def test_additive(self):
        self.assertIsNone(result["fullCost"])
        self.assertFalse(result["acceptance"])
        for family in result["families"].values():
            routes = family["routes"]
            self.assertIsNone(routes["handwritten"]["callersAB"])
            for arm, row in routes.items():
                for cat in ("mechanical", "authored", "total"):
                    self.check_pair(row["mutatorObserver"], cat)
                    self.check_pair(family["bundleGenerated"], cat)
                    if arm != "handwritten":
                        self.check_pair(row["callersAB"], cat)
                        self.assertEqual(row["total"][cat], row["callersAB"]["union"][cat])
                    for key in ("tokens", "lines"):
                        actual = sum(x.get(cat, {}).get(key, 0) for x in row["sites"].values())
                        self.assertEqual(actual, row["total"][cat][key])
                if arm != "handwritten":
                    m = family["modules"]["routes"][arm]
                    for key in ("tokens", "lines"):
                        self.assertEqual(m["whole"][key], row["total"]["total"][key]
                                         + m["remainingDirect"][key] + m["unallocated"][key])
            for field in ("tokens", "lines"):
                self.assertEqual(family["wholeDirect"]["total"][field], family["union"]["total"][field]
                                 + sum(e["total"][field] for e in family["extra"].values()))
        for values in result["wholeOrdersQueueUnique"].values():
            self.check_pair(values)
        self.assertEqual(result["wholeOrdersQueueUnique"]["generated"]["overlap"]["tokens"], 9130)

    def test_distinct_scopes(self):
        for family, pair, expected in [("Queue", "AB", [1604, 1596, 2460, 2452]),
                                       ("Unique", "BC", [1412, 1397, 2511, 2496])]:
            table = result["families"][family]["matching"]
            self.assertEqual(pair, table["pair"])
            for arm, tokens in zip(("direct", "matcher", "adapter", "both"), expected):
                costs = table["totals"][arm]["callers"]
                self.check_pair(costs)
                self.assertEqual(costs["union"]["tokens"], tokens)
        acc = result["accumulator"]
        for p, fee, get, both in [("A", 4, 272, 9949), ("C", 4, 304, 10960), ("D", 5, 511, 12886)]:
            row = acc["providers"][p]
            self.assertEqual(row["constructor"], fee)
            self.assertEqual(row["observer"]["authored"]["tokens"], get)
            self.assertEqual(row["bothClients"]["authored"]["tokens"], both)
        for change in acc["changes"].values():
            self.check_pair(change, "authored")

    def test_bad_spans(self):
        for family, mod, before, after in [
                ("Queue", "Methods", "15:*", "0:*"), ("Queue", "Methods", "144:*", "143:*"),
                ("Queue", "Link", "9:b:C", "9:bb:C"), ("Unique", "Link", "12:b:C", "12:h:C"),
                ("Unique", "Record", "93:*:L", "93:*:Q"), ("Unique", "Guard", "P:self", "P:other"),
                ("Queue", "Methods", "113:*:P:empty", "113:*:P:pop"),
                ("Queue", "@QueueDescription", "g:C:linkA", "g:C:linkB"),
                ("Unique", "@Unique", "x:T:movePair", "g:T:assign"),
                ("Unique", "@Unique", "g:T:registration", "g:T:install"),
                ("Unique", "Unwind", "135:bg:P:catchB", "135:bg:P:callerA")]:
            modified = maps[family][mod].replace(before, after)
            self.assertNotEqual(modified, maps[family][mod])
            with self.subTest(mod=mod, mutation=after), self.assertRaises(ValueError):
                data, _ = c["partition"](family, {**maps[family], mod: modified}, lines)
                c["anchor"](data, family, raw)

    def test_bad_input(self):
        first = c["PINS"].read_text().splitlines()[0]
        for line in (first + "\n" + first, "0"*64 + first[64:], first[:66] + "../x"):
            with self.assertRaises(ValueError):
                c["pins"](line)
        data, _ = c["partition"]("Queue", maps["Queue"], lines)
        f = c["path"]("Queue", "@QueueDescription")
        with self.assertRaises(ValueError):
            c["anchor"](data, "Queue", {**raw, f:raw[f].replace("· = 20", "· = 10")})


if __name__ == "__main__":
    unittest.main()
