"""Invent all sources and logs. The in-process mock executables cannot launch children."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic_ns
from types import SimpleNamespace as NS
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import b1_edit as e
import test_b1_edit_trace as trace_fixture


def encode(x):
    return (json.dumps(x, sort_keys=True, indent=2) + "\n").encode()


def emit(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(data if isinstance(data, bytes) else data.encode())


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


class Profile:
    def __init__(self, label, side):
        self.name, self.side = label, side
        self.rules = ["probe.one", "probe.two"]
        self.ordinals = [0]

    def roots(self):
        return [self.name + ".parent", self.name + ".getter"]


class Runtime(unittest.TestCase):
    def setUp(self):
        guard = patch.object(subprocess, "Popen", side_effect=AssertionError("forbidden child"))
        guard.start()
        self.addCleanup(guard.stop)
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.src, self.runroot = self.root / "project", self.root / "jobs"
        self.calls = []
        self.fail = self.wrong_replay = self.skipped = False
        self.version = "invented/test:v1"
        emit(self.src / "lean-toolchain", self.version + "\n")
        self.lean = self.root / "lean"
        self.names = ("MeasuredCount", "MeasuredReset")
        self.base = NS(encode=encode, write=emit, job=self.mock_job,
            NAMES=self.names, check_support=self.check_support, jobcost=NS(
                successful=self.successful, serial=self.serial))
        self.bound = NS(ranked=NS(trial=self.base, COMMON={"GetterData","ReceiptProfiles","Observers"}, parent=lambda c, _: "original "+c),
            src=NS(ROOT=self.src, TOML="mock Lake\n"), CASES=[Profile("Count","A"),Profile("Reset","B")],
            w=NS(proposals=self.proposals, wrap=lambda x:x),
            parent=lambda c, mode:f"import EditInputs\ncost_theorem {c.name} {mode}\n",
            reader=NS(read=read, digest=digest, measure=self.measure, layout=self.layout))
        self.buildlog = NS(LIB=Path(".lake/build/lib/lean"), IR=Path(".lake/build/ir"),
                           _job=lambda _, logs, n: ((logs / (n+".stdout")).read_text(), self.lean),
                           _trace=self.trace, **trace_fixture.fake_lake())
        import b1_edit_lake as lake
        mock_modules = patch.dict(sys.modules)
        loader = patch.object(lake, "load_warm", return_value=(self.bound, self.buildlog, NS()))
        loader.start()
        self.addCleanup(loader.stop)
        mock_modules.start()
        self.addCleanup(mock_modules.stop)
        for name in ("b1_edit_arm", "b1_edit_baseline", "b1_edit_join"):
            sys.modules.pop(name, None)
        oldpath = patch.object(sys, "path", sys.path.copy())
        oldpath.start()
        self.addCleanup(oldpath.stop)
        import b1_edit_arm
        self.arm = b1_edit_arm
        self.pins = {}
        for name in self.arm.EXTRAS | {"GetterData", "ReceiptProfiles", "Observers"}:
            self.pins[name+".olean"] = dict(path=name, sha256=sha256(name.encode()).hexdigest())

    def proposals(self, base, case, mode):
        paths = [base / "getters" / ("getter"+case.side+".dag.json")] if mode != "direct" else []
        if mode == "subproof":
            paths += [base / "nodes" / (case.name.lower()+s) for s in (".json",".dag.json")]
        return paths

    def check_support(self, path, pins, modules):
        self.assertEqual(pins, self.pins)
        for mod in modules:
            self.assertTrue((path / self.arm.LIB / (mod+".olean")).is_file())

    def successful(self, cmd, raw, measured):
        self.assertTrue(measured)
        self.assertEqual(cmd["watch"], "mock")
        e.need(raw["code"] == 0 and raw["usage"]["outcome"] == "passed", "child exit")
        return ({k:v for k,v in cmd.items() if k!="watch"},
                {k:v for k,v in raw.items() if k not in ("watch","usage")})

    def serial(self, rows):
        end = 0
        for row in rows:
            e.need(end <= row["usage"]["startNs"], "serial order")
            end = row["usage"]["endNs"]

    def seed(self, folder, clean):
        pkg = folder / "original"
        emit(folder / "prepare/support.json", encode(self.pins))
        for name,p in self.pins.items():
            emit(pkg / self.arm.LIB / name, p["path"])
        emit(pkg/"lean-toolchain", self.version+"\n")
        emit(pkg/"lakefile.toml", self.bound.src.TOML)
        emit(pkg/"EditInputs.lean", "common")
        if not clean:
            for mod in ("EditInputs", *self.names):
                for rel in self.arm.artifacts(mod):
                    f = pkg/rel
                    if not f.exists():
                        emit(f, "original "+mod.removeprefix("Measured") if rel.endswith(".lean") else "prior")
            trace_fixture.fixture(pkg, "EditInputs", self.lean, "direct")
            for c in self.bound.CASES:
                for f in self.proposals(folder, c, "subproof"):
                    emit(f, "example "+f.name)

    def setup_role(self, case="edit-a", arm="subproof", trial=1, output="fresh"):
        row = next(k for k, arms in e.ARMS.items() if arm in arms)
        r = self.arm.request(row, case, trial, output, arm)
        child, origin, baseline = self.arm.paths(self.runroot, r)
        child.parent.mkdir(parents=True, exist_ok=True)
        if not baseline.exists():
            self.seed(baseline, False)
        if arm == "clean":
            self.seed(origin, True)
        self.role, self.folder, self.origin = r, child, origin
        return r

    def trace(self, package, name, *args):
        rows = read(package / self.arm.LIB / (name+".trace"))["log"]
        return None, [r["level"]+": "+r["message"] for r in rows]

    def mock_job(self, logs, tag, package, args, **extra):
        self.calls.append((tag,args))
        now = monotonic_ns()
        cmd = dict(args=args, cwd=str(package), env=self.arm.environment() | extra, timeout=240, watch="mock")
        emit(logs/(tag+".cmd"), encode(cmd))
        out = ""
        if self.fail:
            err = "failed mock"
        elif args[0] == "leanchecker":
            out, err = "replaying "+("other" if self.wrong_replay else args[-1])+"\n", ""
        else:
            err = ""
            for rel in self.arm.artifacts(tag):
                if not rel.endswith(".lean"):
                    p = package/rel
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_text("new")
            out = trace_fixture.fixture(package, tag, self.lean, self.role["mode"])
        if self.skipped:
            out = out.replace("Built ", "Replayed ")
        emit(logs/(tag+".stdout"), out)
        emit(logs/(tag+".stderr"), err)
        end = monotonic_ns()
        usage = dict(startNs=now, endNs=end, outcome="failed" if self.fail else "passed")
        emit(logs/(tag+".status"), encode(dict(cmd, code=int(self.fail), elapsedNs=end-now,
             stdout=digest(logs/(tag+".stdout")), stderr=digest(logs/(tag+".stderr")), usage=usage)))
        e.need(not self.fail, "mock failure")
        return out, err

    def layout(self, _, source):
        return [("proof", source.index(b"cost_theorem "), len(source))]

    def measure(self, case, mode, source, output):
        self.assertEqual(output, "proof" if mode=="subproof" else "choices\nproof")
        return {"proof":case.name, "mode":mode}

    def execute(self):
        return self.arm.run(self.runroot, self.role)

    def check(self):
        return self.arm.check(self.runroot, self.role)

    def test_arms(self):
        for case in e.CASES:
            for arm in e.MODE:
                with self.subTest(case=case, arm=arm):
                    r = self.setup_role(case, arm, trial=2)
                    self.calls.clear()
                    result = self.execute()
                    self.assertEqual(result, self.check())
                    seq = [r["module"],"replay"]
                    if arm == "clean":
                        seq.insert(0,"EditInputs")
                    self.assertEqual([p[0] for p in self.calls], seq)
                    self.assertEqual([p["stage"] for p in result["stages"]], seq)
                    self.assertEqual(self.calls[-2][1],["lake","-v","build","+"+r["module"]+":olean"])
                    self.assertEqual(self.calls[-1][1],["leanchecker","-v",r["module"]])
                    self.assertEqual(len(result["payloads"]),{"direct":0,"declaration":1,"subproof":4}[r["mode"]])
                    self.assertFalse(result["acceptance"])

    def test_ambiguous_toolchain(self):
        with patch.dict("os.environ", {"ELAN_HOME": "/alternate/elan"}):
            with self.assertRaisesRegex(ValueError, "edit toolchain location"):
                self.arm.environment()

    def test_measured_in_dependency_path(self):
        out = "ℹ [3/3] Built EditInputs (118ms)\ntrace: /data/MeasuredCount/build/EditInputs.lean\n"
        self.arm.outcome("EditInputs", "MeasuredCount", out, "")

    def test_stale_warm(self):
        self.setup_role()
        (self.origin/"original/MeasuredCount.lean").write_text("pre-edited")
        with self.assertRaisesRegex(ValueError, "original parent"):
            self.execute()
        self.assertFalse(self.calls)

    def test_unexpected_clean(self):
        self.setup_role(arm="clean")
        emit(self.origin / "original/MeasuredCount.lean", "old")
        with self.assertRaisesRegex(ValueError,"seed inventory"):
            self.execute()

    def test_preferred_forgery(self):
        self.setup_role()
        self.execute()
        (self.folder/"package/count.json").write_text("newer")
        with self.assertRaisesRegex(ValueError,"final package"):
            self.check()

    def test_injected_dependency(self):
        self.setup_role()
        self.execute()
        path = self.folder/"package"/self.arm.LIB/"GetterData.olean"
        path.write_text("hidden result")
        after = self.folder/"logs/after.json"
        after.write_bytes(encode(self.arm.tree(self.folder/"package")))
        with self.assertRaisesRegex(ValueError,"mutated dependency"):
            self.check()

    def test_doubled_log(self):
        self.setup_role()
        self.execute()
        emit(self.folder/"logs/retry.cmd", "{}")
        with self.assertRaisesRegex(ValueError,"stage inventory"):
            self.check()

    def test_cached(self):
        self.setup_role()
        self.skipped = True
        with self.assertRaisesRegex(ValueError, "missing new module"):
            self.execute()
        self.assertEqual([s for s, _ in self.calls], ["MeasuredCount"])
        self.assertFalse((self.folder/"report.json").exists())

    def test_bad_replay(self):
        self.setup_role()
        self.wrong_replay = True
        with self.assertRaisesRegex(ValueError, "named replay"):
            self.execute()
        self.assertFalse((self.folder/"report.json").exists())

    def test_cross_job(self):
        self.setup_role()
        self.execute()
        path = self.folder/"logs/replay.status"
        cmd = self.folder/"logs/replay.cmd"
        for p in (cmd,path):
            p.write_bytes(encode(dict(read(p),args=["leanchecker","-v","Other"])))
        with self.assertRaisesRegex(ValueError,"stage replay"):
            self.check()

    def test_failure_retained(self):
        self.setup_role()
        self.fail = True
        with self.assertRaisesRegex(ValueError,"mock failure"):
            self.execute()
        self.assertTrue((self.folder/"logs/MeasuredCount.status").is_file())
        self.assertFalse((self.folder/"report.json").exists())
        with self.assertRaises(FileExistsError):
            self.execute()

    def test_alias(self):
        self.setup_role()
        os.link(self.origin/"original/MeasuredCount.lean",self.root/"alias")
        with self.assertRaisesRegex(ValueError,"indirect file"):
            self.execute()

    def test_symlink(self):
        self.setup_role()
        (self.origin/"original/future").symlink_to(self.root)
        with self.assertRaisesRegex(ValueError,"indirect tree"):
            self.execute()

    def test_report(self):
        self.setup_role()
        self.execute()
        path = self.folder/"report.json"
        path.write_bytes(encode(dict(read(path), roots=[])))
        with self.assertRaisesRegex(ValueError,"different observation"):
            self.check()

    def test_command(self):
        r = self.setup_role()
        slot = dict(r, condition=None, lane="serial", slot=r["key"][5:])
        files = {}
        for name in [self.arm.SELF, "verification/deterministic/b1_edit.py",
                     "verification/deterministic/b1_edit_lake.py",
                     *("verification/deterministic/warm/"+s+".py" for s in
                       ["bound","whole","check_whole","buildlog","ranked","trial","sources","jobcost"])]:
            emit(self.src/name, "mock input")
            files[name] = dict(sha256=digest(self.src/name))
        files["lean-toolchain"] = dict(sha256=digest(self.src/"lean-toolchain"))
        source = dict(files=files,commit="revision")
        job = self.arm.bind(self.runroot, source, slot)
        self.assertEqual(job["argv"], [sys.executable,"-IB",self.arm.SELF,"run",str(self.runroot),
                                      "reuse","edit-a","1","fresh","subproof"])
        self.execute()
        profile = dict(r,command=e.key(job),review=e.key("review"),wave=1)
        report = digest(self.folder/"report.json")
        obs = self.arm.checked_observation(self.runroot, source, slot, profile, report)
        self.assertEqual(obs["role"],e.key(profile))
        with self.assertRaisesRegex(ValueError,"supervisor pin"):
            self.arm.checked_observation(self.runroot,source,slot,profile,e.key("other"))
        with self.assertRaisesRegex(ValueError,"reviewed arm command"):
            self.arm.checked_observation(self.runroot,source,slot,dict(profile,command=e.key("other")),report)


if __name__ == "__main__":
    unittest.main()
