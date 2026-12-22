"""Reconstruct the public Lean scope from source bytes and independent ledgers."""
from collections import defaultdict
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bindings import ROOT, count, require
import retained as r
import spans
from test_support import audit, check_report, merge, reconstruct, verified_report
from test_historic import independent, CODES


def equal(actual, wanted, name):
    require(count.canonical(actual) == count.canonical(wanted), "mismatch " + name)


def prior_rows(parts, additional):
    rows = []
    for first, last, n, origin, claims, _, _ in parts:
        if origin == "unknown" or origin == "traversal":
            continue
        source = next(k for k in ("review", "views", "pair", "inventory") if k in claims)
        rows.append([first, last, claims[source], n, origin])
    return sorted(rows + additional)


def verify(g, categories, prior, historical, union):
    source = g["sources"]
    meter = count.readers()[2]
    names = {p for p, meta in source.items() if meta["expandedClosure"] and p.endswith(".lean")}
    table = json.loads(r.BOOK.read_bytes())
    require(count.digest(r.BOOK.read_bytes()) == r.PIN and table.keys() <= names, "additional sources")
    prices, layers, basis = {}, defaultdict(set), defaultdict(dict)
    equal(sorted(union["files"]), sorted(names), "file roster")
    for path in names:
        info = source[path]
        actual = union["files"][path]
        if info["kind"] == "generatedLean":
            require(path not in table, "charge on generated output")
            layer = "generated"
            rows = [[1, info["lines"], layer, info["tokens"], layer]]
            size = {k: info[k] for k in ("lines", "tokens")}
            price = dict(generated=size, total=size)
        else:
            parts = Path(path).parts
            layer = ("fixtures" if parts[0] == "tests" else "machine" if len(parts) == 2 else parts[1])
            text = meter["strip_comments"]((ROOT / path).read_text(), ".lean")
            tokens = [len(meter["WORD"].findall(l)) for l in text.split("\n")[:info["lines"]]]
            additional = []
            for origin, book in (("support", prior), ("historic", historical)):
                if path in book["files"]:
                    additional.extend([*item, origin] for item in book["files"][path]["intervals"])
            for part in table.get(path, "").split():
                first, last = map(int, part.split(":")[0].split("-"))
                additional.append([first, last, CODES[part[-1]], sum(tokens[first-1:last]), "retained"])
            rows = prior_rows(categories["files"][path], additional)
            idx, lines = 1, {}
            for first, last, role, n, basis_id in rows:
                require(first == idx and first <= last and n == sum(tokens[first-1:last]), "partition " + path)
                for i in range(first, last+1):
                    lines[i] = role, (), (), tokens[i-1]
                    basis[basis_id][path, i] = lines[i]
                idx = last+1
            require(idx == info["lines"] + 1, "unpriced tail")
            price = spans.price(lines, lines)
        equal(actual, dict(sha256=info["sha256"], scope=layer, intervals=rows, price=price), path)
        prices[path] = price
        layers[layer].add(path)

    def total(paths):
        return merge(prices[p] for p in paths)

    equal(union["scope"], {k: total(v) for k, v in layers.items()}, "scope")
    equal(union["basis"], {k: spans.price(v, v) for k, v in basis.items()}, "basis")
    order = prior["order"]
    for arm in ("expanded", "declared"):
        tasks = {t: {p for p in names if t in source[p][arm+"Closure"]} for t in order}
        paths = set.union(*tasks.values())

        def marginal(walk):
            first = {p: next(t for t in walk if p in tasks[t]) for p in paths}
            return {t: total(p for p in paths if first[p] == t) for t in walk}

        expected = dict(union=total(paths), byTask={t: total(ps) for t, ps in tasks.items()},
                        forward=marginal(order), backward=marginal(order[::-1]))
        equal(union[arm], expected, arm)
    meta = {k: v for k, v in union.items() if k not in {"scope", "files", "basis", "expanded", "declared"}}
    equal(meta, dict(schema="theseus.lean-union/1", graph=count.digest(count.canonical(g)), ledger=r.PIN,
                     historic=count.digest(count.canonical(historical)), historyChecked=prior["historyChecked"],
                     columns=["first", "last", "category", "tokens", "origin"], order=order,
                     previousWalk=categories["categories"]["traversal"],
                     disputedInventory=categories["alternatives"]["inventory"],
                     sharedDeduction=0, acceptance=False, matchedEffort=None), "metadata")


class Retained(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graph, cls.cats, cls.supp, cls.old, cls.result = map(verified_report, inputs)
        check_report(reconstruct(cls.graph), cls.cats)
        audit(cls.graph, cls.cats, cls.supp, history)
        equal(cls.old, independent(cls.graph, cls.cats, cls.supp), "historic")
        cls.book = r.ledger()

    def test_union(self):
        verify(self.graph, self.cats, self.supp, self.old, self.result)
        self.assertEqual(len(self.book), 698)
        self.assertEqual(sum(len(row.split()) for row in self.book.values()), 8356)
        self.assertEqual(len(self.result["files"]), 1102)
        union = self.result["expanded"]["union"]
        self.assertEqual(union["handwritten"], dict(lines=109278, tokens=1417105))
        self.assertEqual(union["generated"], dict(lines=50565, tokens=524263))
        self.assertEqual(union["mechanical"]["tokens"], 874724)
        self.assertEqual(union["authored"]["tokens"], 1324368)

    def test_overlap(self):
        path = "Theseus/Logic/Specs.lean"
        for changed, error in [
            ("1-14:c", "outside reviewed mask"),
            ("1-11:s 10-11:s", "overlap or bounds"),
            ("1-10:s", "incomplete mask"),
            (self.book[path].replace("1-11:s", "1-11:h"), "category substitution"),
        ]:
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, error):
                r.assign(self.graph, self.cats, self.supp, self.old, {**self.book, path: changed})

    def test_exclusions(self):
        path = "tests/framework/WhileSearch.lean"
        missing = dict(self.book)
        del missing[path]
        with self.assertRaisesRegex(ValueError, "incomplete mask"):
            r.assign(self.graph, self.cats, self.supp, self.old, missing)
        with self.assertRaisesRegex(ValueError, "wrong kind"):
            p = next(p for p in self.result["files"] if p.startswith("generated/"))
            r.assign(self.graph, self.cats, self.supp, self.old, {**self.book, p: "1-1:p"})

    def test_table(self):
        doc = (r.HERE / "retained.md").read_text()
        for name, price in self.result["expanded"]["byTask"].items():
            vals = [price[k]["tokens"] for k in ("handwritten", "mechanical", "authored", "generated")]
            vals.extend(self.result["expanded"][k][name]["handwritten"]["tokens"] for k in ("forward", "backward"))
            self.assertIn("| " + name + " | " + " | ".join(f"{v:,}" for v in vals) + " |", doc)
        if history:
            self.assertIn(count.digest(count.canonical(self.result)), doc)


if __name__ == "__main__":
    history = "--check-history" in sys.argv
    if history:
        sys.argv.remove("--check-history")
    inputs = list(map(Path, sys.argv[1:6]))
    del sys.argv[1:6]
    unittest.main(verbosity=2)
