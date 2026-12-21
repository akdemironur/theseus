"""Small fixture controls for the copies, sidecar stamps and named replay receipts."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import review as r
import trial as t


class Warm(unittest.TestCase):
    def test_public_sources(self):
        for case in t.CASES:
            first, direct, second = [t.consumer(case, arm, {}).decode()
                                     for arm in ("original", "direct", "direct")]
            self.assertEqual(direct, second)
            self.assertIn("let carry", first)
            self.assertIn("have old : Plan.Checked", first)
            self.assertIn("resolve_file%", direct)
            self.assertNotIn("reopen_", direct)
            self.assertNotIn("load_file%", direct)
            self.assertEqual(direct.count("cost_theorem "), 2)
            for arm in ("original", "direct", "subproof"):
                self.assertIn("have old : Plan.Checked", t.src.version(case, arm))
                self.assertIn("old.exchange current", t.src.version(case, arm))
        with self.assertRaisesRegex(ValueError, "unknown arm"):
            t.consumer("Count", "bad", {})

    def test_proposal(self):
        for case, (side, *_) in t.CASES.items():
            stem = case.lower()
            data = {stem + ".json": b"policy", stem + ".dag.json": b"node",
                    f"getter{side}.dag.json": b"getter"}
            baseline = t.consumer(case, "subproof", data)
            for item in data:
                self.assertNotEqual(baseline, t.consumer(case, "subproof", {**data, item: b"stale"}))
                with self.assertRaisesRegex(ValueError, "sidecar set"):
                    t.consumer(case, "subproof", {k: v for k, v in data.items() if k != item})
            for arm in ("original", "direct"):
                with self.assertRaisesRegex(ValueError, "sidecar set"):
                    t.consumer(case, arm, data)

    def test_payload_matches(self):
        with tempfile.TemporaryDirectory() as out:
            root = Path(out)
            files = {"reset.json": b"tape", "reset.dag.json": b"node", "getterB.dag.json": b"getter"}
            for name, data in files.items():
                t.write(root / name, data)
            audit = root / t.LIB / "reset.dag.json"
            t.write(audit, b"node")
            t.write(root / "MeasuredReset.lean", t.consumer("Reset", "subproof", files))
            def check(payloads):
                r.check_inputs(root, "subproof", "Reset", payloads)
            check(files)
            with self.assertRaisesRegex(ValueError, "unbound module"):
                check({**files, "reset.dag.json": b"other"})
            audit.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "different audit"):
                check(files)
            (root / "getterB.dag.json").write_bytes(b"stale")
            with self.assertRaisesRegex(ValueError, "different source"):
                check(files)

    def test_build_set(self):
        keys = [str(p) for name in t.NAMES for p in
                [name + ".lean", t.LIB / (name + ".olean"), t.LIB / (name + ".trace")]]
        before = dict.fromkeys(keys + ["unrelated.olean"], "old")
        after = {**before, **dict.fromkeys(keys, "new")}
        r.compare_files(before, after, set())
        for key in keys:
            with self.assertRaisesRegex(ValueError, "stale"):
                r.compare_files(before, {**after, key: "old"}, set())
        with self.assertRaisesRegex(ValueError, "changed support"):
            r.compare_files(before, {**after, "unrelated.olean": "new"}, set())
        with self.assertRaisesRegex(ValueError, "unexpected build"):
            r.compare_files(before, {**after, "other.olean": "extra"}, set())

    def test_replay(self):
        with tempfile.TemporaryDirectory() as out:
            root = Path(out)
            base = dict(cwd=out, args=["leanchecker", "-v", *t.NAMES], timeout=240,
                        env={"LEAN_NUM_THREADS": "1", "LEAN_PATH": out})
            t.write(root / "replay.cmd", t.encode(base))
            t.write(root / "replay.stderr", b"")
            def record(names):
                raw = "".join("replaying " + n + "\n" for n in names).encode()
                (root / "replay.stdout").write_bytes(raw)
                (root / "replay.status").write_bytes(t.encode(dict(base, code=0, elapsedNs=1,
                    stdout=t.sha(raw), stderr=t.sha(b""))))
                r.replay(root, root, t.NAMES, [root])
            record(t.NAMES)
            for wrong in [t.NAMES[:1], t.NAMES + t.NAMES, ("EditInputs", t.NAMES[1])]:
                with self.assertRaisesRegex(ValueError, "incomplete kernel"):
                    record(wrong)
            (root / "replay.stderr").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "changed log"):
                r.replay(root, root, t.NAMES, [root])


if __name__ == "__main__":
    unittest.main()
