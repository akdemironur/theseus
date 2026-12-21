"""Static controls. Run with python3 -IB test_buildlog.py BUILDS.

BUILDS contains direct/, subproof/ and the corresponding -logs directories.
All mutations are in-memory substitutions over saved evidence.
"""
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import buildlog as b
import metrics

BUILDS = None


class BuildLogTests(unittest.TestCase):
    def setUp(self):
        if BUILDS is None:
            self.skipTest("supply the saved builds directory")
        self.root = BUILDS / "direct"
        self.logs = BUILDS / "direct-logs"
        self.name = "MeasuredCount"
        self.trace = self.root / b.LIB / (self.name + ".trace")
        self.stdout = self.logs / (self.name + ".stdout")
        self.status = self.logs / (self.name + ".status")

    def test_records(self):
        for arm in ("direct", "subproof"):
            root, logs = BUILDS / arm, BUILDS / (arm + "-logs")
            for case in ("Count", "Reset"):
                with self.subTest(case=case, arm=arm):
                    raw = (logs / ("Measured" + case + ".stdout")).read_text()
                    lines = [s.split(": ", 2)[2] for s in raw.splitlines() if s.startswith("info: ")]
                    self.assertEqual(b.read(root, logs, case, arm), metrics.read(case, arm, lines))

    def reject(self, changes, reason):
        # Refresh outer digests so each deeper mutation reaches its own check.
        after = b._read(self.logs / "after.json")
        files = {}
        for p, value in changes.items():
            data = value.encode() if isinstance(value, str) else json.dumps(value).encode()
            files[p] = data
            if p.is_relative_to(self.root):
                after[str(p.relative_to(self.root))] = sha256(data).hexdigest()
        files[self.logs / "after.json"] = json.dumps(after).encode()
        if self.stdout in files:
            status = dict(b._read(self.status), stdout=sha256(files[self.stdout]).hexdigest())
            files[self.status] = json.dumps(status).encode()
        real = Path.read_bytes
        with patch.object(Path, "read_bytes", lambda p: files[p] if p in files else real(p)):
            with self.assertRaisesRegex(ValueError, reason):
                b.read(self.root, self.logs, "Count", "direct")

    def test_own_build(self):
        raw = self.stdout.read_text()
        self.reject({self.stdout: raw.replace("Built MeasuredCount", "Replayed MeasuredCount")}, "Built")
        self.reject({self.stdout: raw.replace("Replayed EditInputs", "Built EditInputs")}, "mismatch")
        self.reject({self.stdout: raw + raw}, "mismatch")
        self.reject({self.stdout: raw.replace("-j1", "-j2")}, "mismatch")
        self.reject({self.status: dict(b._read(self.status), elapsedNs=240_000_000_001)}, "elapsed")
        self.reject({self.status: dict(b._read(self.status), code=False)}, "status")
        self.reject({self.status: dict(b._read(self.status), stdout="0" * 64)}, "status")
        self.reject({self.stdout.with_suffix(".stderr"): "warning"}, "stderr")
        cmd = self.status.with_suffix(".cmd")
        self.reject({cmd: dict(b._read(cmd), args=["lake", "build"])}, "invocation")

    def test_trace_setup_and_artifacts(self):
        trace = b._read(self.trace)
        self.reject({self.trace: dict(trace, synthetic=True)}, "trace MeasuredCount")
        self.reject({self.trace: dict(trace, depHash="bad")}, "fingerprint")
        trace["inputs"][3][0] = "wrong.lean"
        self.reject({self.trace: trace}, "inputs MeasuredCount")
        setup = self.root / b.IR / (self.name + ".setup.json")
        self.reject({setup: dict(b._read(setup), plugins=["unreviewed"])}, "setup")
        self.reject({setup: dict(b._read(setup), importArts={})}, "setup")
        self.reject({self.trace.with_suffix(".olean.hash"): "0" * 16}, "trace MeasuredCount")
        self.reject({self.root / "EditInputs.lean": "changed"}, "unexpected reuse")
        before = self.logs / "before.json"
        copy = b._read(before)
        rel = str(b.LIB / (self.name + ".olean"))
        copy[rel] = b._digest(self.root / rel)
        self.reject({before: copy}, "unexpected reuse")

    def test_consistent_log_tampering(self):
        trace = self.trace.read_text()
        raw = self.stdout.read_text()
        cost = next(s for s in raw.splitlines() if "theseus.command-cost/2" in s)
        where = cost.split(": ", 2)[1]
        for old, new, reason in [
            ("-DElab.async=false", "-DElab.async=true", "inputs MeasuredCount"),
            (where, "MeasuredCount.lean:1:0", "location"),
            ("Count.Replay.exchanged", "OwnerReset.Replay.exchanged", "axiom coverage"),
        ]:
            with self.subTest(old=old):
                self.assertIn(old, trace)
                self.assertIn(old, raw)
                self.reject({self.trace: trace.replace(old, new), self.stdout: raw.replace(old, new)}, reason)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    BUILDS = Path(sys.argv.pop()).resolve(strict=True)
    unittest.main(verbosity=2)
