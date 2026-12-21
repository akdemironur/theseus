"""Recount the reviewed supplement without the production interval expander."""
from collections import Counter, defaultdict
from copy import deepcopy
from pathlib import Path
import json
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import support as s
from test_attribute import check_report, reconstruct
from bindings import count, require, ROOT


def verified_report(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    require(raw == count.canonical(data), "noncanonical " + path.name)
    return data


def merge(prices):
    out = defaultdict(Counter)
    for charge in prices:
        for family, amounts in charge.items():
            out[family].update(amounts)
    return dict(out)


def audit(g, categories, result, verify_history):
    def same(a, b, field):
        require(count.canonical(a) == count.canonical(b), "incorrect " + field)

    table = s.read_ledger()
    records = table["files"]
    all_files = g["sources"]
    same(result["historyChecked"], verify_history, "history mode")
    same(result["ledger"], s.PIN, "assignment identity")
    same(result["graph"], count.digest(count.canonical(g)), "graph identity")
    same(result["categories"], count.digest(count.canonical(categories)), "category identity")
    same(result["history"], table["history"], "historical identity")
    unknown = {p for p, rs in categories["files"].items() if any(r[3] == "unknown" for r in rs)}
    history = (s.original(unknown) if verify_history else
               {p: records[p]["old"] if p in records else all_files[p]["sha256"] for p in unknown})
    same(count.digest(count.canonical(history)), table["history"], "original files")
    expected = {p for p in unknown if all_files[p]["sha256"] != history[p]}
    require(expected == records.keys() == result["files"].keys(), "support coverage")
    groups, jobs, prices = defaultdict(set), defaultdict(set), {}
    meter = count.readers()[2]
    names = dict(zip("scmridpahz", ["setup", "specification", "model", "representation",
                 "invariant", "domain", "proof", "adapter", "hint", "audit"], strict=True))
    for p in expected:
        meta = all_files[p]
        old = history[p]
        role = "added" if old is None else "changed"
        usage = meta["expandedClosure"]
        book = records[p]
        require(book["current"] == meta["sha256"] and book["old"] == old, "support digest")
        require(all(row[3] == "unknown" and not row[6] for row in categories["files"][p]), "overlap")
        raw = (ROOT / p).read_bytes()
        same(count.digest(raw), meta["sha256"], "support source")
        text = meter["strip_comments"](raw.decode(), ".lean")
        tokens = [len(meter["WORD"].findall(line)) for line in text.split("\n")[:meta["lines"]]]
        charge, rows, pos = defaultdict(Counter), [], 0
        for pair in book["ranges"].split():
            high, key = pair.split(":")
            end, label = int(high), names[key]
            require(pos < end <= len(tokens), "coverage")
            price = sum(tokens[pos:end])
            unit = dict(lines=end-pos, tokens=price)
            rows.append([pos+1, end, label, price])
            buckets = [label, "total", "handwritten"]
            if key in "pah":
                buckets.append("mechanical")
            if key not in "sz":
                buckets.append("authored")
            for b in buckets:
                charge[b].update(unit)
            pos = end
        require(pos == meta["lines"] and charge["total"]["tokens"] == meta["tokens"], "file total")
        same(result["files"][p], dict(intervals=rows, tags=book["tags"], original=old,
             edition=role, sha256=book["current"], price=charge, tasks=usage), "line assignment " + p)
        prices[p] = charge
        for task in usage:
            jobs[task].add(p)
        for label in ("frequency-" + str(len(usage)), role, book["tags"][0]):
            groups[label].add(p)

    def price(paths):
        return merge(prices[p] for p in paths)

    order = [r["id"] for r in json.loads((s.HERE.parent / "applications.json").read_bytes())["rows"]]
    same(result["order"], order, "task order")
    same(result["groups"], {name: price(paths) for name, paths in groups.items()}, "group costs")
    same(result["supplemental"], price(expected), "supplement")
    same(result["pricedUnion"], merge([price(expected), categories["assignedAndExtension"]]), "priced union")
    same(result["byTask"], {name: price(jobs[name]) for name in order}, "task costs")
    for label, walk in [("forward", order), ("backward", order[::-1])]:
        # Each file belongs to the first referencing task in this order.
        owners = {p: t for t in walk[::-1] for p in jobs[t]}
        require(owners.keys() == expected, "missing consumer")
        same(result[label], {t: price(p for p in expected if owners[p] == t) for t in order}, label)
    rest = unknown - expected
    retained = [r for p in rest for r in categories["files"][p] if r[3] == "unknown"]
    same(result["retainedUnknown"], dict(files=len(rest), lines=sum(r[1]-r[0]+1 for r in retained),
                                        tokens=sum(r[2] for r in retained)), "residual")
    require(result["schema"] == "theseus.support-cost/1" and result["acceptance"] is False
            and result["fullAttribution"] is None, "unearned credit")
    require(set(result) == set("schema graph ledger categories history historyChecked files supplemental "
                               "pricedUnion retainedUnknown groups byTask forward order backward "
                               "fullAttribution acceptance".split()), "unexpected report fields")


class Support(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.g, cls.c, cls.r = map(verified_report, inputs)
        check_report(reconstruct(cls.g), cls.c)

    def test_prices(self):
        audit(self.g, self.c, self.r, check_history)
        self.assertEqual(sum(len(r["intervals"]) for r in self.r["files"].values()), 1536)
        self.assertEqual(self.r["supplemental"]["mechanical"], dict(lines=8888, tokens=116838))
        self.assertEqual(self.r["retainedUnknown"]["tokens"], 804618)

    def test_documented_costs(self):
        doc = (s.HERE / "support.md").read_text()
        scopes = ("handwritten", "mechanical", "authored")
        for name, row in self.r["byTask"].items():
            values = [row[k]["tokens"] for k in scopes]
            values.extend(self.r[arm][name].get("handwritten", {}).get("tokens", 0)
                          for arm in ("forward", "backward"))
            self.assertIn("| " + name + " | " + " | ".join(f"{v:,}" for v in values) + " |", doc)
        for code, label in s.CATEGORIES.items():
            price = self.r["supplemental"][label]
            lines, tokens = price["lines"], price["tokens"]
            self.assertRegex(doc, rf"\| `{code}` \| [^|]+ \| {lines:,} \| {tokens:,} \|")

    def test_wrong_edition(self):
        bad = deepcopy(self.g)
        name = next(iter(self.r["files"]))
        bad["sources"][name]["sha256"] = "0"*64
        with self.assertRaisesRegex(ValueError, "edition mismatch"):
            s.layer(bad, self.c, s.read_ledger())

    def test_wrong_scope(self):
        name = next(iter(self.r["files"]))
        for field, replacement, reason in [("ranges", "9:s 8:p", "end"), ("ranges", "2:a", "tail"),
                                           ("ranges", "5:g", "code"), ("old", "0"*64, "original")]:
            ledger = s.read_ledger()
            ledger["files"][name][field] = replacement
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, reason):
                s.layer(self.g, self.c, ledger)
        ledger = s.read_ledger()
        del ledger["files"][name]
        with self.assertRaisesRegex(ValueError, "original"):
            s.layer(self.g, self.c, ledger)

    def test_forged_report(self):
        bad = deepcopy(self.r)
        name = next(iter(bad["files"]))
        bad["files"][name]["edition"] = "retained"
        with self.assertRaisesRegex(ValueError, "line assignment"):
            audit(self.g, self.c, bad, check_history)
        for field in ("forward", "backward", "byTask", "groups", "retainedUnknown"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                audit(self.g, self.c, {**self.r, field: {}}, check_history)


if __name__ == "__main__":
    check_history = "--check-history" in sys.argv
    if check_history:
        sys.argv.remove("--check-history")
    inputs = [Path(p) for p in sys.argv[1:4]]
    del sys.argv[1:4]
    unittest.main(verbosity=2)
