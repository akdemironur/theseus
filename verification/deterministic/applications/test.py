#!/usr/bin/env python3
"""Offline source-map controls. All edits stay in memory."""
import copy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check


class Applications(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.book = check.parse(check.DATA.read_bytes())

    def test_public(self):
        sites = check.check(self.book)
        self.assertEqual(list(sites), check.IDS)
        self.assertEqual(len(sites), 11)
        self.assertIn("tests/framework/tree/TreeBody.lean#Theseus.Tests.TreeBody.optIn", sites["tree"])
        self.assertIn("tests/framework/invoke/Queue.lean#InvokeCases.Queue.witness", sites["queue"])

    def test_inputs(self):
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            check.parse('{"transfer":false,"transfer":true}')
        for f in ("../docs/Logic.md", "examples/../docs/Logic.md", "/etc/passwd", "tests/.git/config"):
            with self.subTest(path=f), self.assertRaisesRegex(ValueError, "unsafe path"):
                check.source(f)

    def test_distinct_links(self):
        rows = {r["id"]: r["evidence"] for r in self.book["rows"]}
        changes = [
            ("search", "link", "verifiedPointer", rows["search"]["launch"][5], "missing schema link"),
            ("search", "outcome", "exactGuarded", None, "missing schema link"),
            ("fifo", "witness", "twoPushes", None, "missing linked equal responses"),
            ("fifo", "diagnostic", "reusedKey", None, "missing linked equal responses"),
        ]
        for key, role, decl, old, error in changes:
            trial = copy.deepcopy(self.book)
            scope = next(r for r in trial["rows"] if r["id"] == key)["evidence"][role]
            scope.remove(next(ref for ref in scope if ref.endswith("." + decl)))
            if old:
                scope.append(old)
            with self.subTest(declaration=decl), self.assertRaisesRegex(ValueError, error):
                check.check(trial)

    def test_drift(self):
        read = check.source
        for target in ("examples/library/search.hpp", "tests/framework/invoke/Check.lean",
                       "tests/framework/lifetime/GrowthCases.lean", check.PLAN):
            def changed(f):
                return read(f) + (b"\n" if f == target else b"")
            with self.subTest(file=target), patch.object(check, "source", changed):
                with self.assertRaisesRegex(ValueError, "source drift"):
                    check.check(self.book)

    def test_mutations(self):
        cases = [
            ("unsupported credit", lambda b, a: b.update(acceptance=True)),
            ("unsupported credit", lambda b, a: b.update(transfer=True)),
            ("task order", lambda b, a: b["rows"].pop()),
            ("task order", lambda b, a: b["rows"].reverse()),
            ("source inventory", lambda b, a: b["pins"].pop(check.PLAN)),
            ("unobserved result", lambda b, a: a.update(fullChargedCost=0)),
            ("unobserved result", lambda b, a: a.update(blindedPair=True)),
            ("incomplete review", lambda b, a: a.update(manual="")),
            ("wrong selection", lambda b, a: a.update(site="award_missing")),
            ("expected profile", lambda b, a: a.update(assistance="domain-assisted")),
            ("wrong invocation", lambda b, a: a["job"].update(command="true")),
            ("launch anchors", lambda b, a: a["evidence"].update(
                launch=["Theseus/Applications/Award.lean#Theseus.Applications.awardCaller"])),
            ("missing declaration", lambda b, a: a["evidence"]["client"].append(
                "tests/framework/invoke/Public.lean#InvokeCases.Public.nobody")),
            ("missing generated reference", lambda b, a: a["evidence"].update(
                witness=["tests/framework/invoke/Award.lean#InvokeCases.Award.verified"])),
            ("missing or duplicate diagnostic", lambda b, a: a["evidence"].update(diagnostic=[])),
            ("review changed", lambda b, a: a.update(result="Unreviewed result")),
        ]
        for message, change in cases:
            trial = copy.deepcopy(self.book)
            change(trial, trial["rows"][0])
            with self.subTest(mutation=message), self.assertRaisesRegex(ValueError, message):
                check.check(trial)


if __name__ == "__main__":
    unittest.main()
