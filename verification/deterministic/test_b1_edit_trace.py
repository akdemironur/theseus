"""Invented Lake traces and isolated parser checks. No warm imports or subprocesses."""
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace as NS
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
LIB, IR = Path(".lake/build/lib/lean"), Path(".lake/build/ir")
ZERO, HASH = "0" * 16, "a" * 16


def require(ok, why):
    if not ok:
        raise ValueError(why)


def fingerprint(x):
    require(isinstance(x, str) and re.fullmatch("[0-9a-f]{16}", x), "fingerprint")
    return x


def fake_lake():
    return dict(NIL=ZERO, VERSION="mock version", _fingerprint=fingerprint,
                NAMES=dict(MeasuredReset="reset", MeasuredCount="count", EditInputs="inputs"))


def read(path):
    return json.loads(path.read_bytes())


def command(pkg, mod, lean):
    lib, ir = pkg / LIB, pkg / IR
    return (f".> LEAN_PATH={lib} {lean} -j1 -DElab.async=false {pkg}/{mod}.lean "
            f"-o {lib}/{mod}.olean -i {lib}/{mod}.ilean -c {ir}/{mod}.c "
            f"--setup {ir}/{mod}.setup.json --json")


def fixture(pkg, mod, lean, mode):
    """The arm and baseline doubles share the same invented protocol, independent of the reader."""
    lib, ir = pkg / LIB, pkg / IR
    dep = mod == "EditInputs"
    imports = {} if dep else {"EditInputs": [[str(lib / "EditInputs.olean")]]}
    setup = dict(plugins=[], dynlibs=[], options={}, package="theseusEdit", name=mod,
                 isModule=False, importArts=imports)
    (ir / (mod + ".setup.json")).write_text(json.dumps(setup))
    logs = [dict(level="trace", message=command(pkg, mod, lean))]
    if not dep:
        n = len((pkg / (mod + ".lean")).read_text().splitlines())
        for msg in (["choices"] if mode != "subproof" else []) + ["proof"]:
            logs.append(dict(level="info", message=f"{mod}.lean:{n}:0: {msg}"))
    for suffix, directory in [(".olean", lib), (".ilean", lib), (".c", ir)]:
        (directory / (mod + suffix + ".hash")).write_text(HASH)
    outputs = dict(m=False, o=[HASH+".olean"], i=HASH+".ilean", c=HASH+".c")
    deps = ZERO if dep else [["EditInputs transitive imports (legacy)", ZERO],
                             ["EditInputs:importAllArts", HASH]]
    inputs = [
        ["deps", [[f"theseusEdit/{mod}:extraDep", "3bbcb9642bf89ff6"], ["imports", deps]]],
        ["libs", [["import dynlibs", ZERO], ["package external libraries", ZERO],
                  ["module dynlibs", ZERO], ["module plugins", ZERO]]],
        ["mock version", "485c9e081f019b16"], [str(pkg / (mod+".lean")), HASH],
        ["options", ZERO], ["isModule: false", "feefd2a0d3a1847e"],
        ["Module.name: "+mod, fake_lake()["NAMES"][mod]],
        ["Package.id?: (some theseusEdit)", "3bc5cc3a8ba9b3f9"],
        ["Module.leanArgs: #[-j1, -DElab.async=false]", "51a3ec7fa20ddf4f"]]
    data = dict(inputs=inputs, synthetic=False, schemaVersion="2025-09-10",
                log=logs, outputs=outputs, depHash=HASH)
    (lib / (mod+".trace")).write_text(json.dumps(data))
    if dep:
        return ("✔ [0/3] Ran job computation\n✔ [1/3] Ran theseusEdit:extraDep\n"
                "✔ [2/3] Ran theseusEdit/EditInputs:extraDep\nℹ [3/3] Built EditInputs (20ms)\n"
                f"trace: {logs[0]['message']}\nBuild completed successfully (3 jobs).\n")
    old = read(lib / "EditInputs.trace")["log"][0]["message"]
    return ("✔ [0/6] Ran job computation\n✔ [1/6] Ran theseusEdit:extraDep\n"
            f"✔ [2/6] Ran theseusEdit/{mod}:extraDep\n✔ [3/6] Ran theseusEdit/EditInputs:extraDep\n"
            f"ℹ [4/6] Replayed EditInputs\ntrace: {old}\n✔ [5/6] Ran EditInputs:irArts\n"
            f"ℹ [6/6] Built {mod} (20ms)\n" +
            "".join(f"{r['level']}: {r['message']}\n" for r in logs) +
            "Build completed successfully (6 jobs).\n")


class Trace(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        guard = patch.object(subprocess, "Popen", side_effect=AssertionError("forbidden process"))
        guard.start()
        cls.addClassCleanup(guard.stop)
        spec = spec_from_file_location("synthetic_edit_reader", HERE / "b1_edit_lake.py")
        cls.reader = module_from_spec(spec)
        stub = NS(need=require, key=lambda x: json.dumps(x, sort_keys=True, allow_nan=False))
        with patch.dict(sys.modules, {"b1_edit": stub}):
            spec.loader.exec_module(cls.reader)

    def setUp(self):
        d = TemporaryDirectory(dir=HERE)
        self.addCleanup(d.cleanup)
        self.pkg = Path(d.name)
        self.lake = NS(LIB=LIB, IR=IR, **fake_lake())
        self.lean = self.pkg / "fake" / "lean"
        self.name = "MeasuredCount"
        self.dep = command(self.pkg, "EditInputs", self.lean)
        for p in (LIB, IR):
            (self.pkg / p).mkdir(parents=True)
        self.job = fixture(self.pkg, "EditInputs", self.lean, "direct")
        self.log = self.make(self.name)

    def make(self, name):
        (self.pkg / (name+".lean")).write_text("import EditInputs\nexample : True := True.intro\n")
        return fixture(self.pkg, name, self.lean, "direct")

    def trace(self, name):
        cmd = self.reader.compile_command(self.lake, self.pkg, self.lean, name)
        self.assertEqual(cmd, command(self.pkg, name, self.lean))
        return self.reader.cold_trace(self.lake, NS(read=read), self.pkg, name, cmd)

    def test_cold(self):
        self.assertEqual(self.trace("EditInputs"), ["trace: " + self.dep])
        self.reader.cold_job(self.job, self.dep)
        for mod in (self.name, "MeasuredReset"):
            self.reader.measured_job(self.make(mod), mod, self.dep, self.trace(mod))

    def test_original_replay(self):
        origin = self.pkg / "baseline/original"
        dep = command(origin, "EditInputs", self.lean)
        stdout = self.log.replace(self.dep, dep)
        own = self.trace(self.name)
        self.reader.measured_job(stdout, self.name, dep, own)
        for wrong in (self.dep, command(self.pkg / "other/original", "EditInputs", self.lean)):
            with self.assertRaises(ValueError):
                self.reader.measured_job(stdout, self.name, wrong, own)

    def test_measured_edits(self):
        own = self.trace(self.name)
        for i in range(8):
            rows = self.log.split("\n")
            rows[i] = "unexpected"
            with self.subTest(line=i), self.assertRaises(ValueError):
                self.reader.measured_job("\n".join(rows), self.name, self.dep, own)
        for bad in (self.log.replace("Replayed", "Built"), self.log.replace("Built", "Replayed"),
                    self.log.replace("6 jobs", "9 jobs"), self.log.replace("info: ", "trace: "),
                    self.log.replace("ℹ [6/6]", "stale\nℹ [6/6]"), self.log+"extra\n"):
            with self.assertRaises(ValueError):
                self.reader.measured_job(bad, self.name, self.dep, own)

    def test_cold_edits(self):
        for bad in (self.job.replace("Built", "Replayed"), self.job.replace("3 jobs", "2 jobs"),
                    self.job.replace("job computation", "stale"), self.job.replace(self.dep, "foreign"),
                    self.job.rstrip(), self.job.replace("trace:", "other\ntrace:")):
            with self.assertRaises(ValueError):
                self.reader.cold_job(bad, self.dep)

    def test_fresh_metadata(self):
        for mod in ("EditInputs", self.name):
            path = self.pkg / LIB / (mod + ".trace")
            trace = path.read_bytes()
            for change in [dict(synthetic=0), dict(log=[]), dict(extra="x"), dict(depHash="bad"),
                           dict(outputs={}), dict(inputs=read(self.pkg / LIB /
                                (self.name + ".trace" if mod == "EditInputs" else "EditInputs.trace"))["inputs"])]:
                path.write_text(json.dumps(dict(json.loads(trace), **change)))
                with self.assertRaises((ValueError, TypeError, IndexError)):
                    self.trace(mod)
            path.write_bytes(trace)
            setup = self.pkg / IR / (mod + ".setup.json")
            setup.write_text(json.dumps(dict(read(setup), importArts={"secret": []})))
            with self.assertRaises(ValueError):
                self.trace(mod)

    def test_arm_reader(self):
        # The outer producer checks raw stage receipts, support and inventories. Supply only the
        # part consumed by this reader, with in-memory versions of those separate validators.
        pkg, name = self.pkg, self.name
        prior = pkg / "baseline/original"
        prior.mkdir(parents=True)
        text = (pkg / (name + ".lean")).read_text()
        (pkg / "lakefile.toml").write_text("mock")
        (pkg / "EditInputs.stdout").write_text(self.job)
        measured = [Path(name+".lean"), LIB / (name+".olean"), LIB / (name+".trace")]
        (pkg / measured[1]).write_text("new")
        for rel in measured:
            (prior / rel).parent.mkdir(parents=True, exist_ok=True)
            (prior / rel).write_text("old")
        snapshots = {"after.json": {str(f): (pkg/f).read_text() for f in measured},
                     name+".cmd": dict(env={}), name+".status": dict(usage={})}
        case = NS(name="Count", rules=[], ordinals=[], side="A")
        check = NS(read=lambda f: snapshots[f.name] if f.name in snapshots else read(f),
                   digest=lambda f: "status" if f.name.endswith(".status") else f.read_text(),
                   layout=lambda c, source: [("proof", source.index(b"example"), len(source))],
                   measure=lambda *a: a[-1])
        cost = NS(successful=lambda cmd, status, measured: (cmd, status))
        bound = NS(reader=check, ranked=NS(trial=NS(jobcost=cost)), CASES=[case],
                   parent=lambda *_: text, src=NS(ROOT=pkg / "src", TOML="mock"),
                   w=NS(proposals=lambda *_: [], wrap=lambda x: x))
        self.lake._job = lambda *_: (stdout, self.lean)
        self.lake._trace = lambda _, mod, *_a: (None, ["trace: "+dep] if mod=="EditInputs" else self.trace(name))
        def observe():
            owner = dict(arm=arm, mode="direct", module=name, directory=pkg.name, ownerDirectory=pkg.name)
            return self.reader.read(owner, pkg.parent, pkg, pkg, prior.parent, modules=(bound,self.lake,None))
        for arm in ("clean", "warm-lake"):
            snapshots["before.json"] = {} if arm=="clean" else {str(f):"old" for f in measured}
            dep = self.dep if arm=="clean" else command(prior, "EditInputs", self.lean)
            stdout = self.log.replace(self.dep, dep)
            self.assertEqual(observe()["view"], "choices\nproof")
            dep = command(pkg / "alien/original", "EditInputs", self.lean)
            stdout = self.log.replace(self.dep, dep)
            with self.assertRaises(ValueError):
                observe()

    def test_sidecar(self):
        (self.pkg / IR / "EditInputs.c.hash").write_text("b"*16)
        with self.assertRaises(ValueError):
            self.trace("EditInputs")


if __name__ == "__main__":
    unittest.main()
