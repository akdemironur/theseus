"""Check the retained intervals against the declaration inventory and lexical source."""
from collections import Counter, defaultdict
from pathlib import Path
import json
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import historic as h
from bindings import ROOT, count, require
from test_support import audit, check_report, merge, reconstruct, verified_report

CODES = dict(zip("scmridpahz", "setup specification model representation invariant domain "
                 "proof adapter hint audit".split(), strict=True))


def independent(g, categories, prior):
    # Read the original intervals instead of deriving the mask from historicShared.
    inventory = json.loads((ROOT / "verification/inventory.json").read_bytes())
    files = g["sources"]
    mask = defaultdict(set)
    for item in inventory["shared"]:
        p = item["path"]
        if p not in files or not (files[p]["expandedClosure"] or files[p]["sharedClosure"]):
            continue
        require(item["category"] == "shared", "not shared")
        low, high = item.get("lines", [1, files[p]["lines"]])
        mask[p].update(range(low, high + 1))
    table = json.loads(h.LEDGER.read_bytes())
    require(count.digest(h.LEDGER.read_bytes()) == h.PIN and mask.keys() == table.keys(), "ledger coverage")
    meter = count.readers()[2]
    order = prior["order"]
    prices, details, groups = {}, {}, defaultdict(set)
    for p, wanted in mask.items():
        raw = (ROOT / p).read_bytes()
        digest = count.digest(raw)
        require(digest == inventory["files"][p] == files[p]["sha256"], "source hash")
        eligible = {i for a, b, _, status, *_ in categories["files"][p] if status == "unknown"
                    for i in range(a, b+1)}
        require(wanted <= eligible and p not in prior["files"], "already charged")
        cleaned = meter["strip_comments"](raw.decode(), ".lean")
        tokens = {i: len(meter["WORD"].findall(line)) for i, line in enumerate(cleaned.split("\n"), 1)}
        sums, lines, emitted = defaultdict(Counter), [], []
        for span in table[p].split():
            bounds, code = span.split(":")
            a, b = map(int, bounds.split("-"))
            rows = list(range(a, b+1))
            require(rows, "empty interval")
            lines.extend(rows)
            total = sum(tokens[i] for i in rows)
            emitted.append([a, b, CODES[code], total])
            labels = [CODES[code], "total", "handwritten"]
            if code in "pah":
                labels.append("mechanical")
            if code not in "sz":
                labels.append("authored")
            for label in labels:
                sums[label].update(lines=len(rows), tokens=total)
        require(lines == sorted(wanted), "intervals disagree with declaration inventory")
        uses = files[p]["expandedClosure"]
        details[p] = dict(sha256=digest, intervals=emitted, price=dict(sums), tasks=uses)
        prices[p] = sums
        groups[p.rsplit("/", 1)[0]].add(p)
        groups["frequency-" + str(len(uses))].add(p)

    def cost(paths):
        return merge(prices[p] for p in paths)

    def charge(walk):
        first = {p: next(t for t in walk if t in details[p]["tasks"]) for p in mask}
        return {t: cost(p for p in mask if first[p] == t) for t in order}

    remaining = [(p, end - start + 1, n) for p, rows in categories["files"].items()
                 if p not in prior["files"] for start, end, n, state, _, _, old in rows
                 if state == "unknown" and not old]
    total = cost(mask)
    return dict(schema="theseus.historic-cost/1", graph=count.digest(count.canonical(g)),
                ledger=h.PIN, mask=h.MASK, historyChecked=prior["historyChecked"],
                inventory=count.digest((ROOT / "verification/inventory.json").read_bytes()),
                support=count.digest(count.canonical(prior)), files=details, historic=total,
                pricedUnion=merge([prior["pricedUnion"], total]),
                groups={k: cost(v) for k, v in groups.items()},
                retainedUnknown=dict(files=len({p for p, _, _ in remaining}),
                                     lines=sum(n for _, n, _ in remaining), tokens=sum(n for _, _, n in remaining)),
                order=order, byTask={t: cost(p for p in mask if t in details[p]["tasks"]) for t in order},
                forward=charge(order), backward=charge(order[::-1]),
                sharedDeduction=0, fullAttribution=None, acceptance=False)


class Historic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.g, cls.c, cls.prior, cls.result = map(verified_report, inputs)
        check_report(reconstruct(cls.g), cls.c)
        audit(cls.g, cls.c, cls.prior, history)
        cls.ledger = h.read_ledger()

    def test_source(self):
        self.assertEqual(count.canonical(self.result), count.canonical(independent(self.g, self.c, self.prior)))
        self.assertEqual(self.result["retainedUnknown"], dict(files=697, lines=57062, tokens=676823))
        self.assertEqual(sum(len(x["intervals"]) for x in self.result["files"].values()), 1470)

    def test_coverage(self):
        p = "Theseus/Logic/Specs.lean"
        for replacement, error in [
            ("12-22:c 49-51:c 53-57:c 59-64:c", "outside reviewed mask"),
            ("12-14:c 14-14:p", "overlap or bounds"),
            ("12-14:q", "invalid interval"),
            ("12-14:c", "incomplete mask"),
            (self.ledger[p].replace("21-22:r", "21-22:c"), "category substitution"),
        ]:
            with self.subTest(edit=replacement), self.assertRaisesRegex(ValueError, error):
                h.layer(self.g, self.c, self.prior, dict(self.ledger, **{p: replacement}))

    def test_drift(self):
        p = "Theseus/Logic/Contracts.lean"
        changed = {**self.g["sources"][p], "sha256": "0" * 64}
        g = {**self.g, "sources": {**self.g["sources"], p: changed}}
        with self.assertRaisesRegex(ValueError, "input drift"):
            h.layer(g, self.c, self.prior, self.ledger)
        prior = {**self.prior, "files": {**self.prior["files"], p: {}}}
        with self.assertRaisesRegex(ValueError, "outside reviewed mask"):
            h.layer(self.g, self.c, prior, self.ledger)

    def test_documented_costs(self):
        text = (h.HERE / "historic.md").read_text()
        for t, price in self.result["byTask"].items():
            values = [price[b]["tokens"] for b in ("handwritten", "mechanical", "authored")]
            values.extend(self.result[k][t].get("total", {}).get("tokens", 0) for k in ("forward", "backward"))
            self.assertIn("| " + t + " | " + " | ".join(f"{v:,}" for v in values) + " |", text)
        if history:
            self.assertIn(count.digest(count.canonical(self.result)), text)


if __name__ == "__main__":
    history = "--check-history" in sys.argv
    if history:
        sys.argv.remove("--check-history")
    inputs = list(map(Path, sys.argv[1:5]))
    del sys.argv[1:5]
    unittest.main(verbosity=2)
