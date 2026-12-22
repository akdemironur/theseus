"""Synthetic preflight, system objects and import closures. Never start a producer."""
from dataclasses import replace
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
with patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected process")):
    import b1_edit_review as r
    import test_b1_edit_support as fixture


class Consumption(unittest.TestCase):
    def setUp(self):
        f = self.f = fixture.Inventory()
        self.addCleanup(f.doCleanups)
        f.setUp()
        req = f.request
        self.pin = req.review
        self.inv = f.verify()
        self.enterContext(patch.object(r, "ROOT", req.project))
        self.enterContext(patch.object(r.sys, "executable", str(req.python)))
        self.enterContext(patch.object(r.join.arm, "environment", return_value={"PATH": str(req.prefix / "bin")}))
        self.enterContext(patch.object(r.shutil, "which", return_value=str(req.clang)))
        self.enterContext(patch.object(r.base, "sources", return_value=f.inputs))
        self.enterContext(patch.object(r.base, "flat_sources", return_value={"TrialImports.lean": b""}))
        self.enterContext(patch.object(r.base, "NATIVE", ("RankCount",)))
        self.enterContext(patch.object(r.base, "prerequisites", return_value=(f.roots, dict(self.inv.inputs))))
        self.enterContext(patch.object(r, "monotonic_ns", side_effect=[105, 110]))
        self.args = f.src, self.pin, f.request, f.receipt, f.pin

    def prep(self, n):
        f = self.f
        mode = "baseline" if n < 40 else "clean"
        req = r.join.arm.request("edit", "edit-a", 1, "fresh", "clean")
        req["key"] = "slot/" + r.key(n)
        folder = f.base / req["key"] / mode
        local = folder / "objects"
        for leaf in f.built:
            fixture.put(local/leaf, (f.local/leaf).read_bytes())
        raw = f.raw.replace(str(f.local).encode(), str(local).encode())
        sha = fixture.put(folder/"logs/closure.stdout", raw)
        pin = fixture.put(folder/"logs/closure.status", r.base.t.encode(dict(stdout=sha)))
        fixture.put(folder/"prepare/support.json", r.base.t.encode(f.staged))
        return dict(role=req, mode=mode, inputs=dict(self.inv.inputs), tree=r.key(r.base.tree(folder)),
                    stages=[dict(name="closure", receipt=pin)],
                    support=r.key({n: row["sha256"] for n, row in f.staged.items()}))

    def folder(self, root, req, mode):
        return root / req["key"] / mode

    def consume(self, prep):
        with patch.object(r.base, "scope", self.folder):
            return r.consumed(self.inv, self.f.base, prep)

    def test_preflight(self):
        stamp = r.preflight(*self.args)
        self.assertEqual(stamp, dict(schema="theseus.b1-edit-preflight/1", review=self.pin,
                                     startNs=105, endNs=110, origin=self.f.pin))

    def test_different_tools(self):
        for field in ("clang", "python", "prefix", "project"):
            request = replace(self.f.request, **{field:self.f.base})
            with self.subTest(tool=field), self.assertRaisesRegex(ValueError, "origin locations"):
                r.origin(self.f.src, self.pin, request, self.f.receipt, self.f.pin, 105)

    def test_origin_review(self):
        with self.assertRaisesRegex(ValueError, "origin review"):
            r.origin(self.f.src, "9"*64, *self.args[2:], 105)

    def test_stale_after_preflight(self):
        prep = self.prep(0)
        self.assertEqual(self.consume(prep)["modules"], len(self.f.lines))
        dep = self.f.roots["system"]/"Lean/Kernel.ir.sig"
        fixture.put(dep, b"different system input")
        with self.assertRaisesRegex(ValueError, "changed dependency"):
            self.consume(prep)

    def test_resealed_staging(self):
        prep = self.prep(1)
        self.f.staged["Qq.olean"]["sha256"] = "7"*64
        folder = self.folder(self.f.base, prep["role"], prep["mode"])
        fixture.put(folder/"prepare/support.json", r.base.t.encode(self.f.staged))
        prep.update(support=r.key({n:v["sha256"] for n,v in self.f.staged.items()}),
                    tree=r.key(r.base.tree(folder)))
        with self.assertRaisesRegex(ValueError, "staged dependency mismatch"):
            self.consume(prep)

    def test_transcript_and_inputs(self):
        prep = self.prep(2)
        with self.assertRaisesRegex(ValueError, "different preparation"):
            self.consume(dict(prep, inputs={}))
        folder = self.folder(self.f.base, prep["role"], prep["mode"])
        fixture.put(folder/"logs/closure.stdout", b"Init\n")
        with self.assertRaisesRegex(ValueError, "closure transcript"):
            self.consume(prep)

    def test_whole_series(self):
        f = self.f
        def record(name, data):
            path = f.base/name
            return path, fixture.put(path, r.support.encode(data))
        snap, snapshot = record("source", dict(source=f.src))
        review, pin = record("review", dict(snapshot=snapshot))
        request = replace(f.request, review=pin)
        receipt, origin_pin = record("origin", r.support.describe(f.src, request, f.inputs))
        before, before_pin = record("stamp", r.preflight(f.src, pin, request, receipt, origin_pin))
        ledger = [dict(preparation=[self.prep(i)]) for i in range(60)]
        with patch.object(r.base, "scope", self.folder), \
             patch.object(r, "check", return_value=dict(measured=dict(ledger=ledger))):
            def read(start):
                log, log_pin = record("events", dict(measured=[dict(startNs=start)]))
                return r.supported(None, snap, None, review, pin, f.base, None, None, None, log, log_pin,
                                   request=request, receipt=receipt, origin_pin=origin_pin,
                                   before=before, before_pin=before_pin)
            data = read(111)
            self.assertFalse(data["acceptance"])
            self.assertEqual(len(data["consumed"]), 60)
            self.assertEqual({s["origin"] for s in data["consumed"]}, {origin_pin})
            with self.assertRaisesRegex(ValueError, "late preflight"):
                read(109)
            ledger[-1] = ledger[0]
            with self.assertRaisesRegex(ValueError, "origin coverage"):
                read(111)


if __name__ == "__main__":
    unittest.main()
