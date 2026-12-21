#!/usr/bin/env python3
"""Small lexical and graph controls. Read an existing report without rescanning."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import count as c


def verify(r):
    files = r["sources"]
    c.require(len(r["tasks"]) == r["entries"] == 11 and r["acceptance"] is False
              and r["authored"] is None and r["mechanical"] is None, "claims")
    pins = {p: f["sha256"] for p, f in files.items()}
    c.require(c.digest(c.canonical(pins)) == r["sourceSet"], "digest")
    c.require(c.totals(files, files) == r["allImports"], "all files")
    rows = r["tasks"]
    reached = set()
    for name, row in rows.items():
        refs = {ref for role in row["roles"].values() for ref in role["refs"]}
        c.require(refs == row["sourceLines"].keys(), "site mismatch")
        roots = {ref.split("#")[0] for ref in refs}
        declared = {p for p, f in files.items() if name in f["declaredBy"]}
        targets = {p for p, f in files.items() if name in f["inScope"]}
        c.require(roots <= declared <= targets, "inclusion")
        pending, seen = list(declared), set()
        while pending:
            p = pending.pop()
            if p not in seen:
                seen.add(p)
                pending.extend(q for e in files[p]["imports"] for q in e["paths"])
        c.require(seen == targets, "missed edge")
        reached.update(targets)
        for scope, paths in (("direct", roots), ("declared", declared), ("imports", targets)):
            c.require(c.totals(files, paths) == row["scopes"][scope], scope)
    c.require(c.totals(files, set(files) - reached) == r["sharedOutsideRows"], "outside")
    for scope, s in r["byScope"].items():
        for cls in c.CLASSES:
            for unit in ("files", "lines", "tokens"):
                usage = Counter({int(k): v[cls][unit] for k, v in s["byFrequency"].items()})
                raw = sum(x["scopes"][scope][cls][unit] for x in rows.values())
                total = s["union"][cls][unit]
                c.require(total == usage.total() and raw == sum(k*v for k, v in usage.items())
                          and raw == total + s["excess"][cls][unit], "overlap")


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _, cls.traversal, cls.meter = c.readers()

    def test_whole_file_parity(self):
        p = "Theseus/Library/Recovery/Body.lean"
        source = (c.ROOT / p).read_bytes()
        self.assertEqual(c.kind(p, source.decode()), "generatedLean")
        self.assertEqual(c.kind(p, "-- prose\n"), "unmarkedLean")
        tasks = [dict(id=n, kind="body", family="sample", capability="control",
                      corpus="comparison", cost=[dict(path=p, category="generated")])
                 for n in ("first", "second")]
        inv = dict(baseline="control", files={p: c.digest(source)}, tasks=tasks, shared=[])
        priced = self.meter["effort"](inv, c.ROOT)
        self.assertEqual(priced["combined"]["generated"], self.traversal["lexical"](self.meter, p))
        self.assertEqual(priced["exclusive"]["second"], {})

    def test_boundaries(self):
        src = ("/- /- nested -/\nimport Unwanted\n-/\nimport Lean -- ok\n"
               "import Queue\nimport MissingInControl\nimport A B\n")
        deps = c.imports(self.meter, src)
        self.assertEqual([e["status"] for e in deps], ["external", "ambiguous", "missing", "unsupported"])
        self.assertEqual(deps[1]["paths"], ["tests/framework/invoke/Queue.lean",
                                             "tests/framework/views/Queue.lean"])
        self.assertEqual(deps[1]["line"], 5)
        with self.assertRaises(ValueError):
            c.candidates("Theseus../bad")

    def test_diamond(self):
        edges = {"x": {"y", "z"}, "y": {"w"}, "z": {"w"}, "w": set()}
        files = {p: dict(kind="unmarkedLean", tokens=2, lines=1) for p in edges}
        groups = {k: self.traversal["closure"](edges, {k}) for k in ("x", "y", "w")}
        result = c.summary(files, groups)
        self.assertEqual([result[k]["unmarkedLean"]["tokens"]
                          for k in ("union", "exclusiveOnce", "sharedOnce", "excess")], [8, 4, 4, 6])

    def test_report(self):
        report = json.loads(self.report.read_bytes())
        verify(report)
        report["byScope"]["imports"]["excess"]["unmarkedLean"]["tokens"] += 1
        with self.assertRaisesRegex(ValueError, "overlap"):
            verify(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", required=True, type=Path)
    Controls.report = parser.parse_args().report
    unittest.main(argv=[sys.argv[0]], verbosity=2)
