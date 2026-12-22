"""Check source paths, coverage and physical overlap. Does not rerun translation."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import shutil
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bindings as b
import closure as c
import driver_sources
import translations as tr


def read(path):
    return c.count.readers()[0]["parse"](path.read_bytes())


def ensure(ok, why):
    if not ok:
        raise AssertionError(why)


def price(files, names):
    out = {}
    for group in c.count.CLASSES:
        selected = [files[n] for n in set(names) if files[n]["kind"] == group]
        out[group] = dict(files=len(selected), lines=sum(f["lines"] for f in selected),
                          tokens=sum(f["tokens"] for f in selected))
    return out


def audit_inputs(root, report):
    """Reopen all native bindings. Check the exact output set independently."""
    ensure(root.is_absolute() and root.is_dir() and root.resolve() == root, "indirect input")
    table = tr.load()
    names = {unit[0] for unit in table["units"]}
    files, dirs = set(), set()
    for p in root.rglob("*"):
        ensure(not p.is_symlink(), "indirect output")
        ensure(p.is_file() or p.is_dir(), "nonregular output")
        (dirs if p.is_dir() else files).add(str(p.relative_to(root)))
    ensure(files == names and dirs == {str(Path(f).parent) for f in names}, "output inventory")
    origins = report["origins"]
    entries = report["sources"]
    ensure({p for p in entries if p.startswith(b.INPUT)} == {b.INPUT + f for f in names}, "extra binding")
    ensure(set(origins) == {p for p, row in entries.items() if row["kind"] == "generatedLean"},
           "origin membership")
    bindings, pins, emitted = tr.sources(root)
    ensure(names == emitted and origins == bindings, "origin details")
    for name, info in origins.items():
        path = root / name[len(b.INPUT):] if name.startswith(b.INPUT) else b.ROOT / name
        ensure(c.count.digest(path.read_bytes()) == entries[name]["sha256"] == info["sha256"], "binding hash")
    for name, pin in pins.items():
        ensure(entries[name]["sha256"] == pin, "input hash")


def audit(report, book, assigned):
    """Independent traversal from evidence and support, including separate binding contexts."""
    files = report["sources"]

    def walk(roots):
        pending, seen = list(roots), set()
        while pending:
            key = pending.pop()
            if key in seen:
                continue
            seen.add(key)
            if key in report["origins"]:
                pending.extend(report["origins"][key]["files"])
            field = "python" if key.endswith(".py") else "headers"
            if key.endswith((".lean", ".py", "@comparison")):
                pending.extend(edge["target"] for edge in report[field][key] if edge["target"])
        return {n.split("@")[0] for n in seen}

    shared = walk([p for p in book["shared"] if p.endswith((".lean", ".py", ".cpp", ".hpp"))])
    ensure(shared == {p for p, f in files.items() if f["sharedClosure"]}, "shared membership")
    ensure(report["shared"]["whole"] == price(files, shared), "shared subtotal")
    for arm in ("declared", "expanded"):
        rows, frequency = report[arm], Counter()
        for row in book["rows"]:
            key = row["id"]
            roots = {p.split("#")[0] for refs in row["evidence"].values() for p in refs}
            roots.update([row["source"], *row["clients"], *row["headers"]])
            roots.update(p for p in row["support"] if p.endswith((".lean", ".py", ".cpp", ".hpp")))
            if arm == "expanded":
                roots.update(assigned[key])
            reached = walk(roots)
            ensure(reached == {p for p, f in files.items() if key in f[arm+"Closure"]}, "membership")
            ensure(rows["tasks"][key]["whole"] == price(files, reached), "task subtotal")
            ensure(rows["incremental"][key] == price(files, reached-frequency.keys()), "marginal")
            frequency.update(reached)
        totals = rows["frequency"]
        ensure(price(files, frequency) == totals["union"] == rows["union"]["whole"], "union")
        ensure(totals["byFrequency"] == {str(i): price(files, [p for p in frequency if frequency[p] == i])
                                        for i in set(frequency.values())}, "overlap")
        for kind, units in totals["excess"].items():
            for unit, number in units.items():
                charge = sum(row["whole"][kind][unit] for row in rows["tasks"].values())
                ensure(charge - totals["union"][kind][unit] == number, "excess")
    charged = shared | frequency.keys()
    ensure(price(files, charged) == report["all"]["whole"], "total")
    ensure(set(files)-charged == set(report["hashOnly"]+report["omitted"]), "unexplained file")


class Scope(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r = read(REPORT)
        cls.book = read(c.HERE.parent / "applications.json")
        cls.assigned = {row["id"]: set() for row in cls.book["rows"]}
        for group in ("invoke", "other"):
            for p, f in read(c.HERE / (group+"_spans.json"))["files"].items():
                for _, _, _, owners, _ in f["rows"]:
                    for name in owners:
                        cls.assigned[name].add(p)

    def test_native_bindings(self):
        audit_inputs(GENERATED, self.r)
        key = b.INPUT + "pair/AB.lean"
        for field, reason in [("origins", "origin details"), ("sources", "binding hash")]:
            bad = deepcopy(self.r)
            bad[field][key]["sha256"] = "0" * 64
            with self.assertRaisesRegex(AssertionError, reason):
                audit_inputs(GENERATED, bad)

    def test_wrong_tree(self):
        with tempfile.TemporaryDirectory() as d:
            base = Path(d).resolve()
            root = base / "inputs"
            shutil.copytree(GENERATED, root, symlinks=True)
            alias = base / "alias"
            alias.symlink_to(root, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "indirect input"):
                c.report(alias)
            with self.assertRaisesRegex(AssertionError, "indirect input"):
                audit_inputs(alias, self.r)
            m = root / "pair/AB.lean"
            moved = root / "pair/Unexpected.lean"
            m.rename(moved)
            with self.assertRaisesRegex(ValueError, "extra output"):
                tr.sources(root)
            m.symlink_to(moved)
            with self.assertRaisesRegex(ValueError, "indirect output"):
                tr.sources(root)
            m.unlink()
            moved.rename(base / "backup")
            with self.assertRaisesRegex(ValueError, "missing output"):
                tr.sources(root)
            m.write_bytes((base / "backup").read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "translation drift"):
                audit_inputs(root, self.r)
            (root / "extra").mkdir()
            with self.assertRaisesRegex(ValueError, "extra directory"):
                tr.sources(root)
            with self.assertRaisesRegex(AssertionError, "output inventory"):
                audit_inputs(root, self.r)

    def test_costs(self):
        audit(self.r, self.book, self.assigned)
        self.assertEqual(self.r["all"]["reviewed"]["handwritten"]["tokens"], 114137)
        self.assertEqual(self.r["all"]["unclassifiedLean"]["tokens"], 1302968)
        self.assertFalse(self.r["acceptance"])
        self.assertIsNone(self.r["fullAttribution"])
        self.assertEqual(len(self.r["external"]), 10)
        self.assertEqual(len(self.r["hashOnly"]), 6)

    def test_table(self):
        text = Path(__file__).with_name("closure.md").read_text()
        for name in [*self.r["declared"]["tasks"], "Union"]:
            def subtotal(arm):
                rows = self.r[arm]
                return (rows["union"] if name == "Union" else rows["tasks"][name])["whole"]
            amounts = [subtotal("declared")[k]["tokens"] for k in c.count.CLASSES]
            amounts.append(subtotal("expanded")["unmarkedLean"]["tokens"])
            self.assertIn("| " + name + " | " + " | ".join(f"{n:,}" for n in amounts) + " |", text)

    def test_double_charge(self):
        bad = deepcopy(self.r)
        duplicate = self.r["expanded"]["tasks"]["tree"]["whole"]["python"]["tokens"]
        bad["expanded"]["union"]["whole"]["python"]["tokens"] += duplicate
        with self.assertRaisesRegex(AssertionError, "union"):
            audit(bad, self.book, self.assigned)

    def test_repeated_site(self):
        hits = [e["line"] for e in self.r["headers"]["Theseus/Logic.lean"]
                if e["target"] == "Theseus/Logic/CtorArguments.lean"]
        self.assertEqual(hits, [3, 8])

    def test_binding(self):
        # Reconstruct exactly the parsed headers of the two conflicting contexts.
        meter = c.count.readers()[2]
        parts = {p: dict(imports=c.count.imports(meter, (b.ROOT / p).read_text()))
                 for p in [b.ERASE, *(p for p, _ in b.PARENTS), *(p for p, _ in b.CHOICES)]}
        # Include the target nodes. Only the selected parents have outgoing edges in this test.
        emitted = {"comparison/Program.lean", "propagation/Program.lean", "propagation/StrideSource.lean"}
        for key in [*parts, b.COMPARISON]:
            for item in parts[b.physical(key)]["imports"]:
                if item["status"] != "external":
                    parts.setdefault(b.physical(b.select(key, item, emitted)), dict(imports=[]))
        requests = b.requests(parts, GENERATED)
        selected = {b.ERASE, b.COMPARISON, *(p for p, _ in b.PARENTS), *(p for p, _ in b.CHOICES)}
        parsed = b.headers([q for q in requests if q["key"] in selected], c.count.readers()[0]["parse"])
        parsed.update({p: [] for p in set(parts)-selected})
        _, records = b.reconcile(parts, parsed, GENERATED, emitted)
        for key in selected:
            self.assertEqual(records[key], self.r["headers"][key])
        bad = deepcopy(parsed)
        bad[b.ERASE][1]["path"] = bad[b.COMPARISON][1]["path"]
        with self.assertRaisesRegex(ValueError, "resolution mismatch"):
            b.reconcile(parts, bad, GENERATED, emitted)
        for (p, line), name in b.CHOICES.items():
            bad = deepcopy(parsed)
            edge = parts[p]["imports"][line-1]
            wrong, = [v for v in edge["paths"] if v != b.VIEW + name + ".lean"]
            bad[p][line-1]["path"] = str(b.ROOT / wrong)
            with self.assertRaisesRegex(ValueError, "resolution mismatch"):
                b.reconcile(parts, bad, GENERATED, emitted)
        with self.assertRaisesRegex(ValueError, "coverage"):
            b.reconcile(parts, {p: v for p, v in parsed.items() if p != b.COMPARISON}, GENERATED, emitted)

    def test_program_swap(self):
        t = tr.load()
        u, = [u for u in t["units"] if u[0] == "comparison/Program.lean"]
        with self.assertRaisesRegex(ValueError, "definition"):
            tr.verify(GENERATED / "propagation/Program.lean", u, t["sources"])
        with self.assertRaisesRegex(ValueError, "source"):
            tr.verify(GENERATED / u[0], u, {u[2][0]: "0"*64})
        bad = deepcopy(self.r)
        bad["headers"][b.COMPARISON][1]["target"] = "generated/propagation/Program.lean"
        with self.assertRaisesRegex(AssertionError, "shared membership"):
            audit(bad, self.book, self.assigned)

    def test_include(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d).resolve()
            (root / "main.cpp").write_text('#include "a.hpp"\n')
            (root / "dir").mkdir()
            (root / "dir/a.hpp").write_text("#pragma once\n")
            flags = ["--include", "dir", "--link", "dir/a.hpp"]
            self.assertEqual(tr.closure("main.cpp", flags, root)[0], ["main.cpp", "dir/a.hpp"])
            (root / "a.hpp").write_text("#pragma once\n")
            with self.assertRaisesRegex(ValueError, "wrong header"):
                tr.closure("main.cpp", flags, root)
            (root / "main.cpp").write_text("#include ALT\n")
            with self.assertRaisesRegex(ValueError, "nonliteral"):
                tr.closure("main.cpp", flags, root)

    def test_active(self):
        with self.assertRaisesRegex(ValueError, "unknown or ambiguous"):
            driver_sources.imports(driver_sources.DRIVER, "import missing_local_support")
        with self.assertRaisesRegex(ValueError, "conditional import"):
            driver_sources.imports(driver_sources.DRIVER, "if enabled: import catalog")
        files = self.r["sources"]
        charged = set(self.r["python"])
        direct = {driver_sources.DRIVER, driver_sources.CATALOG}
        self.assertEqual(charged, set(driver_sources.PINS))
        self.assertEqual(price(files, direct)["python"], dict(files=2, lines=373, tokens=4310))
        self.assertEqual(price(files, charged - direct)["python"], dict(files=6, lines=1519, tokens=18088))
        self.assertEqual(self.r["all"]["whole"]["python"], dict(files=8, lines=1892, tokens=22398))
        self.assertTrue(charged.isdisjoint(self.r["hashOnly"]))
        self.assertEqual(self.r["hashPrice"], price(files, self.r["hashOnly"])["python"])


if __name__ == "__main__":
    GENERATED, REPORT = [Path(p).absolute() for p in sys.argv[1:3]]
    del sys.argv[1:3]
    unittest.main(verbosity=2)
