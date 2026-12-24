"""Process-free fixtures. No repository trees, commands or old observations are needed."""
import copy
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import b1_launch as x


def put(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw if isinstance(raw, bytes) else x.c.encode(raw))
    return x.digest(path)


def source_pin(folder):
    h = hashlib.sha256()
    def add(path):
        items = sorted(path.iterdir())
        for f in items:
            if f.is_file():
                h.update(json.dumps([str(f.relative_to(folder)), f.stat().st_mode, x.digest(f)]).encode() + b"\n")
        for d in items:
            if d.is_dir() and d.name != ".lake":
                add(d)
    add(folder)
    return h.hexdigest()


class Launch(unittest.TestCase):
    def setUp(self):
        # Standalone synthetic names and bytes. No inherited export, executable or proof.
        home = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.root = home / "proposed"
        self.review = "c" * 64
        self.enterContext(patch.object(x, "ROOT", home / "b1"))
        self.enterContext(patch.object(x, "sources", return_value=None))
        self.enterContext(patch.object(x.build, "environment", return_value={"LEAN_NUM_THREADS": "1"}))
        current, self.project, v1, v2 = x.projects(self.root)
        for folder in x.projects(self.root):
            put(folder / "fuzz/Cargo.lock", b"fixture\n")
            put(folder / x.VENDOR / "SHA256SUMS", b"one\ntwo\n")
            put(folder / "lake-manifest.json",
                dict(packagesDir=".lake/packages", packages=[dict(name=n, rev=r, subDir=None)
                     for n, r in x.build.PINS.items()]))
            put(folder / "lean-toolchain", x.build.LEAN.encode())
        put(self.project / "Main.lean", b"-- generated fixture\n")
        put(self.project / x.build.snap.VERSION, b"contents\n")
        put(self.project / "a/z/file", b"nested\n")
        for n in x.build.PINS:
            (self.project / ".lake/packages" / n).mkdir(parents=True)
        hashes = [source_pin(f) for f in [self.project, v1, v2]]
        policy = dict(plan_sha256="9"*64, preservation=dict(exported_sources=hashes))
        self.enterContext(patch.object(x.c, "policies", return_value=[policy]))
        pins = {p: x.digest(current / p) for p in x.PINS}
        files = {k: dict(sha256=h) for k, h in {**pins, x.MANIFEST:"d"*64}.items()}
        self.src = dict(commit="1"*40, tree="2"*40, files=files)
        self.seals = dict(schema=x.SCHEMA + "/preflight", root=str(self.root), revision=self.src["commit"],
            tree=self.src["tree"], review=self.review, endNs=4, cleanOfflineDependencies=x.build.PINS,
            exports=[dict(name=n, revision=rev, tree=t, archive=str(i)*64, ancestor=True, sourceSha256=hashes[i])
                     for i, (n, (rev, t)) in enumerate(x.EXPORTS.items())], pins=pins, allFourPristine=True,
            inventory=dict(reader=x.public.RECIPES[x.PLAN], path=x.MANIFEST, sha256="d"*64,
                           familyAndStructurePairs=138, distinctSources=308, familyAndCohortCountsChecked=True,
                           frozen_inputs=309))
        self.reservations = {k:x.reservation(self.src,n) for k,n in zip(x.KEYS,x.NAMES)}
        self.reservations[x.build.KEY] = x.build.reservation(self.src)
        self.jobs = x.jobs(self.root, self.src, self.reservations)

    def params(self, i, previous):
        return self.root, self.src, self.jobs[i], self.review, self.seals, previous

    def complete(self, i, previous=None):
        args = self.params(i, previous)
        lo, hi = 10 + i*20, 30 + i*20
        out = self.root / self.jobs[i]["output"]
        rows = []
        for j, s in enumerate(x.dispatch(*args, lo)):
            for k in ("TMPDIR", "EPHYRA_REGRESSIONS_DIR"):
                Path(s["env"][k]).mkdir(parents=True, exist_ok=True)
            h = put(out / s["log"], b"")
            rows.append(dict(**s, sha256=h, exit=0, startNs=lo+2*j, endNs=lo+2*j+1,
                             peakKiB=4, userUs=12, systemUs=10))
        put(out / "commands.json", rows)
        if i:
            for f in (self.project / x.build.CLI, out / "theseus"):
                put(f, b"fixture bytes")
                f.chmod(0o700)
            for top in [self.project, *(self.project / ".lake/packages" / n for n in x.build.PINS)]:
                put(top / x.panel.LIB / "Main.olean", b"olean\x04\x014.37.1\0synthetic")
        receipt = x.supervisor(*args, lo, hi)
        pin = put(out / "receipt.json", receipt)
        before = dict(startNs=lo, endNs=hi, command=x.key(self.jobs[i]), exit=0, sha256=pin)
        return x.check(*args[:4], before, *args[4:]), before

    def test_descriptions(self):
        pins, launch = (x.steps(self.root, name) for name in x.NAMES)
        self.assertEqual([s["cwd"] for s in pins], [str(p / x.VENDOR) for p in x.projects(self.root)] + [str(x.ROOT)])
        self.assertEqual([s["argv"] for s in pins], [["sha256sum","-c","--quiet","SHA256SUMS"]]*4
                         + [["git","diff","--check"]])
        self.assertEqual([s["argv"] for s in launch], [["lake","--no-cache","build","Iris"],
            ["lake","--no-cache","build","theseus","Theseus"], ["sha256sum","-c","--quiet","docs/LogicVersion.sha256"]])
        self.assertTrue(all(s["cwd"] == str(self.project) for s in launch))
        self.assertTrue(all("THESEUS" not in s["env"] for s in pins + launch))
        self.reservations[x.KEYS[0]]["policy"] = "0"*64
        with self.assertRaises(ValueError):
            x.jobs(self.root, self.src, self.reservations)

    def test_observations(self):
        pins, _ = self.complete(0)
        launch, _ = self.complete(1, pins)
        self.assertFalse(launch["acceptance"])
        self.assertEqual(launch["objects"], x.key(x.build.objects(self.project / x.panel.LIB)))
        self.assertEqual(launch["sources"], x.key(x.panel.source_map(self.project)))
        self.assertEqual(launch["cli"], x.digest(self.root / "legacy-launch-build/theseus"))
        self.assertEqual(launch["previous"], pins["observation"])
        current = dict(launch, schema=x.build.SCHEMA, endNs=55)
        start = dict(startNs=50, endNs=55, exit=0, command=current["command"], sha256=current["observation"])
        x.barrier(launch, current, start)
        with self.assertRaises(ValueError):
            x.barrier(launch, current, dict(start, startNs=49))

    def test_stale_archive_or_prebuilt(self):
        source = self.project / "Main.lean"
        mode = source.stat().st_mode
        source.chmod(mode ^ 0o100)
        with self.assertRaisesRegex(ValueError, "source export"):
            x.dispatch(*self.params(0,None), 10)
        source.chmod(mode)
        put(self.project / ".lake/packages/iris/stale.olean", b"stale")
        with self.assertRaisesRegex(ValueError, "existing canonical"):
            x.dispatch(*self.params(0,None), 10)

    def test_cross_pins_and_seals(self):
        for path, field, value in [("inventory","frozen_inputs",308), ("inventory","familyAndCohortCountsChecked",1),
                                   ("inventory","sha256","a"*64), ("exports","tree","e"*40)]:
            changed = copy.deepcopy(self.seals)
            (changed[path][0] if path == "exports" else changed[path])[field] = value
            with self.assertRaises(ValueError):
                x.external(self.root, self.src, self.review, changed, 10)
        put(x.projects(self.root)[3] / "fuzz/Cargo.lock", b"changed")
        with self.assertRaisesRegex(ValueError, "cross-project pins"):
            x.dispatch(*self.params(0,None), 10)

    def test_order_or_wrong_cwd(self):
        previous, _ = self.complete(0)
        with self.assertRaises(ValueError):
            x.dispatch(*self.params(1,previous), 29)
        with self.assertRaises(ValueError):
            x.dispatch(*self.params(1,dict(previous,review="a"*64)), 30)
        path = self.root / "legacy-pins/commands.json"
        rows = json.loads(path.read_bytes())
        rows[1]["cwd"] = rows[2]["cwd"]
        put(path, rows)
        with self.assertRaisesRegex(ValueError, "command"):
            x.supervisor(*self.params(0,None), 10, 30)

    def test_seal_inconsistency(self):
        pins, before = self.complete(0)
        # An authenticated command hash alone cannot substitute a different inventory claim.
        path = self.root / "legacy-pins/receipt.json"
        record = json.loads(path.read_bytes())
        record["result"]["frozen_inputs"] += 1
        args = self.params(0, None)
        changed = dict(before, sha256=put(path, record))
        with self.assertRaisesRegex(ValueError, "reconstructed observations"):
            x.check(*args[:4], changed, *args[4:])
        with self.assertRaises(ValueError):
            x.dispatch(*self.params(1,pins), 30)

    def test_wrong_clock_and_diagnostic(self):
        self.complete(0)
        out = self.root / "legacy-pins"
        path = out / "commands.json"
        rows = json.loads(path.read_bytes())
        put(path, [dict(rows[0], endNs=20), *rows[1:]])
        with self.assertRaisesRegex(ValueError, "clock"):
            x.supervisor(*self.params(0,None), 10, 30)
        rows[1]["sha256"] = put(out / "001.log", b"unexpected diagnostic")
        put(path, rows)
        with self.assertRaisesRegex(ValueError, "pin diagnostic"):
            x.supervisor(*self.params(0,None), 10, 30)

    def test_mutation_after_receipt(self):
        previous, _ = self.complete(0)
        _, before = self.complete(1, previous)
        args = self.params(1, previous)
        put(self.root / "legacy-launch-build/theseus", b"wrong copy")
        with self.assertRaisesRegex(ValueError, "copied CLI"):
            x.check(*args[:4], before, *args[4:])


if __name__ == "__main__":
    unittest.main()
