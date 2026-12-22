"""Synthetic score receipts and public policy checks. No Git query, trial or subprocess."""
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace
import importlib.util
import json
import os
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent


def need(ok, why):
    if not ok:
        raise ValueError(why)


def encoded(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def key(x):
    return sha256(encoded(x)).hexdigest()


def same(a, b, msg):
    need(encoded(a) == encoded(b), msg)


def store(path, x):
    path.write_bytes(encoded(x) + b"\n")


def load(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def pin(x):
    need(re.fullmatch(r"[0-9a-f]{64}", x), "pin")


class Case(unittest.TestCase):
    def setUp(self):
        deny = patch.object(subprocess, "Popen", side_effect=AssertionError("subprocess forbidden"))
        deny.start()
        self.addCleanup(deny.stop)
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name)
        self.src = src = root / "src"
        self.out = root / "out"
        self.out.mkdir()
        self.auto = "slot/" + key("public")
        self.approval = key("approval")
        self.rev = {"commit": "abc", "planSha256": "snapshot"}
        env = patch.dict(os.environ, ELAN_HOME=str(root))
        env.start()
        self.addCleanup(env.stop)
        coverage = SimpleNamespace(need=need, key=key, policies=lambda: (None, None, None),
            check=lambda *_: {"final": list(self.routes.items())},
            read=lambda path, _: self.files[path],
            inventory=lambda *_: ({self.auto: self.slot}, None))
        score = SimpleNamespace(external=load, receipt=self.reader, s=SimpleNamespace(pin=pin),
            snapshot=SimpleNamespace(ROOT=src, encoded=lambda x: encoded(x) + b"\n"),
            d=SimpleNamespace(same=same, read=load, digest=digest),
            lock=SimpleNamespace(revision=lambda _: self.rev))
        spec = importlib.util.spec_from_file_location("b1_score", HERE / "b1_score.py")
        self.b = b = importlib.util.module_from_spec(spec)
        with patch.dict(sys.modules, b1_coverage=coverage, transfer=SimpleNamespace(public_score=score)), \
             patch.object(sys, "path", list(sys.path)):
            spec.loader.exec_module(b)
        paths = {}
        for name in [b.SELF, b.PHASE, "lean-toolchain", "verification/deterministic/transfer/public_score.py"]:
            f = src / name
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text("simulated")
            paths[name] = {"sha256": digest(f)}
        self.slot = dict(row=b.AUTO, arm="unassisted", case="stack", lane="sealed",
                         protocol="first", input="specification-only")
        self.files = {"review": dict(snapshot="snapshot", plan="plan", decisions=[]),
                      "snapshot": dict(source=dict(files=paths))}
        reservations = [dict(keys=[k], lane=lane, revision="abc", policy=key(k), condition=None)
                        for k, lane in ((self.auto, "sealed"), (b.SCORE, "serial"))]
        self.commands = b.jobs(self.out, self.files["snapshot"]["source"], reservations)
        self.files["plan"] = dict(stages=[dict(jobs=[j]) for j in self.commands])
        self.routes = {}
        for j, name in enumerate([*b.SEALS, self.auto, b.SCORE, b.NEXT], 1):
            cmd = next((key(job) for job in self.commands if job["keys"] == [name]), key(name))
            out = b.AUTO if name == self.auto else name
            self.routes[name] = dict(command=cmd, kind="driver", ordinal=0, wave=j, output=out)
            if name != b.NEXT:
                (self.out / out).mkdir()
        self.lock = dict(lock=dict(engine=key("engine")), revision=self.rev)
        store(self.out / b.SEALS[0] / "lock.json", self.lock)
        policy = dict(lock=self.lock["lock"])
        self.prefix = dict(policy=policy, events=[])
        self.before = {}
        self.calls = 0
        for i, gate in enumerate(b.SEALS):
            if i == 0:
                self.write(gate, lock=digest(self.out / gate / "lock.json"), commitment=key(self.lock["lock"]))
                continue
            seal = dict(kind=["contracts", "script", "publication"][i-1],
                        previous=key(self.prefix["events"][-1] if i > 1 else policy), data=key(i))
            self.write(gate, seal=seal)
            self.prefix["events"].append(dict(seal, evidence=self.before[gate]["sha256"]))
        self.file = self.out / b.SEALS[-1] / "prefix.json"
        store(self.file, self.prefix)
        self.publication = key(self.prefix["events"][-1])
        self.attempt = self.out / b.AUTO / "trial"
        (self.attempt / "events").mkdir(parents=True)
        self.manifest = {"case": "finite-open"}
        store(self.attempt / "manifest.json", self.manifest)
        self.make_trial("ok")

    def reader(self, path, lock, lock_pin, policy, publication, prefix):
        self.calls += 1
        same([str(path), lock, lock_pin, policy, publication, prefix],
             [str(self.attempt), self.lock, key(self.lock["lock"]), key(self.prefix["policy"]),
              self.publication, self.prefix], "reader inputs")
        return self.report

    def write(self, k, stdout=b"", stderr=b"", code=0, **extra):
        r = self.routes[k]
        path = self.out / r["output"]
        (path / "stdout").write_bytes(stdout)
        (path / "stderr").write_bytes(stderr)
        start = r["wave"] * 100
        summary = dict(command=r["command"], startNs=start, endNs=start+50, exit=code)
        row = dict(schema=self.b.SCHEMA, review=self.approval, cwd=str(self.src),
                   utcStartNs=start+10000, utcEndNs=start+10050, **summary,
                   stdout=digest(path / "stdout"), stderr=digest(path / "stderr"), **extra)
        store(path / "receipt.json", row)
        sha = digest(path / "receipt.json")
        if k == self.b.SCORE:
            self.pin = sha
        else:
            self.before[k] = dict(**summary, sha256=sha)

    def make_trial(self, kind):
        b = self.b
        ok = kind == "ok"
        begin = dict(time_ns=10510, kind="begin", prev=key(self.manifest))
        close = dict(time_ns=10520, kind=kind, prev=key(begin))
        store(self.attempt / "events/00000000.json", begin)
        store(self.attempt / "events/00000001.json", close)
        index = self.attempt / "index.json"
        if ok:
            store(index, {"rows": [{"elapsed_s": 1e-8}]})
        else:
            index.unlink(missing_ok=True)
        data = dict(phase=12, job="finite-open", credit=False, result={"rows": [{"elapsed_s": 1e-8}]})
        stdout = (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()
        self.write(self.auto, stdout if ok else b"", b"" if ok else b"error", int(not ok),
                   manifest=digest(self.attempt / "manifest.json"), index=digest(index) if ok else None,
                   context=key(self.manifest), firstClose=key(close), publication=self.publication)
        engine = self.lock["lock"]["engine"]
        first = dict(case="finite-open", revision=self.rev, disposition=kind, context=key(self.manifest),
                     firstClose=key(close), publication=self.publication, engine=engine)
        self.first = key(first)
        event = dict(kind=b.SCORE, previous=self.publication, evidence=self.first,
                     data=dict(engine=engine, stack="recorded" if ok else "miss"))
        self.report = dict(first=first, attempts=[kind], head=key(close), event=event,
                           requestedFreshReplay=False, transferCredit=0, inputClass=None)
        self.rescore()

    def rescore(self):
        self.write(self.b.SCORE, encoded(self.report)+b"\n", before=self.before)

    def check(self):
        return self.b.check(None, "snapshot", "plan", "review", self.approval,
                            self.out, self.pin, self.publication, self.first)

    def mutate(self, gate, **changes):
        file = self.out / self.routes[gate]["output"] / "receipt.json"
        store(file, {**load(file), **changes})
        self.before[gate].update({k: v for k, v in changes.items() if k in self.before[gate]},
                                 sha256=digest(file))
        self.rescore()

    def test_binding(self):
        result = self.check()
        self.assertEqual([result[k] for k in ("inputClass", "acceptance", "transferCredit")], [None, False, 0])
        self.assertEqual(result["event"]["data"]["stack"], "recorded")
        self.assertEqual(self.calls, 1)
        self.assertFalse((self.out / "selection").exists())
        a, b = self.commands
        self.assertEqual(a["argv"][-4:], ["run", "12", "finite-open", str(self.attempt)])
        self.assertEqual(b["argv"][-2:], ["observe", str(self.out)])

    def test_handoff(self):
        r = self.check()
        header = dict(command=r["selectionCommand"], review=self.approval,
                      prerequisite=key(r), previous=key(r["event"]), startNs=660, utcStartNs=10660)
        self.b.require_dependency(r, header)
        for attr, bad in [("command", key(0)), ("prerequisite", key(0)), ("previous", key(0)),
                          ("startNs", 649), ("utcStartNs", 10649), ("review", key(0))]:
            with self.subTest(attr=attr), self.assertRaises(ValueError):
                self.b.require_dependency(r, {**header, attr: bad})

    def test_closed_miss(self):
        self.make_trial("failed")
        self.assertEqual(self.check()["event"]["data"]["stack"], "miss")
        self.mutate(self.auto, exit=0)
        with self.assertRaisesRegex(ValueError, "missing failure"):
            self.check()

    def test_hidden_retry(self):
        (self.out / self.b.AUTO / "retry").mkdir()
        with self.assertRaisesRegex(ValueError, "outer files"):
            self.check()
        self.assertEqual(self.calls, 0)

    def test_overlong_attempt(self):
        index = self.attempt / "index.json"
        store(index, {"rows": [{"elapsed_s": 1.0}]})
        self.mutate(self.auto, index=digest(index))
        with self.assertRaisesRegex(ValueError, "impossible stack duration"):
            self.check()

    def test_repair(self):
        self.make_trial("failed")
        self.report.update(attempts=["failed", "ok"], head=key("recovered"))
        self.rescore()
        with self.assertRaisesRegex(ValueError, "first attempt"):
            self.check()

    def test_forged_first(self):
        retained = self.first
        self.make_trial("failed")
        self.first = retained
        with self.assertRaisesRegex(ValueError, "first score pin"):
            self.check()

    def test_substitution_before_scoring(self):
        self.mutate(self.auto, firstClose=key("replacement"))
        with self.assertRaisesRegex(ValueError, "supervised first checkpoint"):
            self.check()

    def test_alternate_snapshot(self):
        self.rev["planSha256"] = key("alternate")
        with self.assertRaisesRegex(ValueError, "canonical B1 plan"):
            self.check()

    def test_wrong_score(self):
        self.report["event"]["data"]["stack"] = "miss"
        self.rescore()
        with self.assertRaisesRegex(ValueError, "first disposition"):
            self.check()

    def test_wrong_publication(self):
        self.publication = key("new seal")
        with self.assertRaisesRegex(ValueError, "witnessed publication"):
            self.check()
        self.assertEqual(self.calls, 0)

    def test_new_contract_receipt(self):
        self.mutate(self.b.SEALS[1], endNs=249)
        with self.assertRaisesRegex(ValueError, "seal evidence"):
            self.check()

    def test_resume_even_if_reviewed(self):
        self.commands[0]["argv"][3] = "resume"
        self.routes[self.auto]["command"] = key(self.commands[0])
        with self.assertRaisesRegex(ValueError, "reviewed route"):
            self.check()

    def test_injected_environment(self):
        self.commands[1]["env"]["LEAN_PATH"] = "/other"
        self.routes[self.b.SCORE]["command"] = key(self.commands[1])
        with self.assertRaisesRegex(ValueError, "reviewed route"):
            self.check()

    def test_late_score(self):
        self.routes[self.b.NEXT]["wave"] = 6
        with self.assertRaisesRegex(ValueError, "barrier"):
            self.check()

    def test_overlap(self):
        self.mutate(self.auto, startNs=449)
        with self.assertRaisesRegex(ValueError, "interval"):
            self.check()

    def test_inner_clock(self):
        self.mutate(self.auto, utcStartNs=10512)
        with self.assertRaisesRegex(ValueError, "journal outside"):
            self.check()

    def test_integer(self):
        self.mutate(self.auto, exit=False)
        with self.assertRaisesRegex(ValueError, "interval"):
            self.check()

    def test_stream(self):
        path = self.out / self.b.AUTO / "stdout"
        path.write_bytes(b"{}\n")
        self.mutate(self.auto, stdout=digest(path))
        with self.assertRaisesRegex(ValueError, "stack streams"):
            self.check()

    def test_observation(self):
        self.pin = key("alien")
        with self.assertRaisesRegex(ValueError, "observation"):
            self.check()

    def test_prefix_only(self):
        self.prefix["events"].append({})
        store(self.file, self.prefix)
        with self.assertRaisesRegex(ValueError, "prefix only"):
            self.check()
        self.assertEqual(self.calls, 0)


if __name__ == "__main__":
    unittest.main()
