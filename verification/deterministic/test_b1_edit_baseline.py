"""Invent all sources and logs. The in-process mock executables cannot launch children."""
from hashlib import sha256
import json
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
        self.name, self.side, self.namespace = label, side, "Synthetic." + label
        self.rules = ["probe.one", "probe.two"]
        self.ordinals = [0]

    def roots(self):
        return [self.name + ".parent", self.name + ".getter"]


class Runtime(unittest.TestCase):
    def setUp(self):
        guard = patch.object(subprocess, "Popen", side_effect=AssertionError("forbidden child"))
        guard.start()
        self.addCleanup(guard.stop)
        folder = TemporaryDirectory(dir=HERE)
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.src, self.runroot = self.root / "project", self.root / "jobs"
        self.calls = []
        self.fail = self.wrong_replay = self.skipped = False
        self.version = "invented/test:v1"
        emit(self.src / "lean-toolchain", self.version + "\n")
        self.lean = self.root / "lean"
        self.names = ("MeasuredCount", "MeasuredReset")
        self.base = NS(encode=encode, write=emit, job=self.arm_job,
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

    def proposals(self, base, case, mode):
        paths = [base / "getters" / ("getter"+case.side+".dag.json")] if mode != "direct" else []
        if mode == "subproof":
            paths += [base / "nodes" / (case.name.lower()+s) for s in (".json",".dag.json")]
        return paths

    def check_support(self, path, pins, modules):
        self.assertEqual((path / "EditInputs.lean").read_text(), self.base.inputs(pins))
        for rel, row in pins.items():
            self.assertEqual(digest(path / self.arm.LIB / rel), row["sha256"])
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

    def trace(self, package, name, *args):
        rows = read(package / self.arm.LIB / (name+".trace"))["log"]
        return None, [r["level"]+": "+r["message"] for r in rows]

    def arm_job(self, logs, tag, package, args, **extra):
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

COMMON = set("""A AB Accumulator AccumulatorPublic B BA CommandCost Compare Count EditA EditB
    EditInputs GetterData Measured MeasuredRecall Observers OwnerDestroy Qq ReceiptProfiles
    Replace Reset ReuseCount ReuseReset Shift""".split())


class Unit:
    def __init__(self, label):
        self.name = "Pair." + label.lower()
        self.path = "examples/" + label + ".hpp"

    def sources(self):
        return [self.path]

    def command(self, module):
        return ["mock", "import", self.path, str(module), "--name", self.name, "--declarations"]


class Producer(Runtime):
    def setUp(self):
        super().setUp()
        home = patch.object(Path, "home", return_value=self.root)
        home.start()
        self.addCleanup(home.stop)
        self.runroot.mkdir()
        packages = {"Qq": None, "iris": "Iris", "batteries": None}
        emit(self.src/"lake-manifest.json",
             encode(dict(packages=[dict(name=k, subDir=v) for k,v in packages.items()])))
        for p, sub in packages.items():
            (self.src/".lake/packages"/p/(sub or "")/self.arm.LIB).mkdir(parents=True)
        tools = Path(self.arm.environment()["PATH"].split(":")[0])
        self.lean = tools / "lean"
        for tool in ("lean", "leanchecker", "lake"):
            emit(tools/tool, "inert " + tool)
        self.sysroot = tools.parent/"lib/lean"
        emit(self.sysroot/"Init.olean", "native")
        emit(self.src/self.arm.LIB/"Theseus/Test.olean", "test")
        self.base.HERE = self.src/"verification/deterministic/warm"
        self.base.BLOCKED = {"OldGetter", "EditInputs", *self.names}
        self.base.INSPECT = self.src/"scripts/ReplayInventory.lean"
        self.base.src = NS(SRC=self.src/"tests/framework/receipts", exporter=lambda name: "export " + name)
        self.base.inputs = lambda pins: "stamp " + e.key(pins)
        self.base.job = self.mock_job
        self.bound.reader.parse = json.loads
        self.bound.ranked.COMMON = COMMON
        self.bound.laws = lambda: {m+".lean":m.encode() for m in ("BindingRead","BoundCount","BoundReset")}
        units = {m: Unit(m) for m in ("A","B","AB","BA")}
        pair = NS(SRC=Path("examples"), BIN=Path(".lake/build/bin/theseus"), UNITS=units)
        emit(self.src/pair.BIN,"inert importer")
        edits = NS(pair=pair, EDITS={m:(m+".hpp", m.encode()+b".hpp", b"new") for m in "AB"},
                   functions=self.functions)
        vars(self.arm.edits).update(vars(edits))
        import b1_edit_baseline as b
        self.b = b
        for name in b.sources():
            if not (self.src/name).exists():
                emit(self.src/name, "invented " + name)
        self.roster = dict(commit="stub",files={name:dict(sha256=digest(self.src/name))
                                             for name in b.sources()})
        self.data, self.replies = {}, {}
        getters = []
        for c in self.bound.CASES:
            leaf = c.name.lower()+".dag.json"
            self.data[leaf] = encode(["theseus.expr.1", [c.name]])
            self.replies[c.name] = json.dumps(dict(owner="Measured"+c.name, parent=c.roots()[0],
                source=dict(consumerArgument=8), bytes=len(self.data[leaf]),
                rejectedControls=["ambiguous", "extra binder", "detached"], direct=[c.namespace+".oldRanking"]))+"\n"
            f = "getter" + c.side + ".dag.json"
            self.data[f] = encode(["getter", c.name])
            getters.append(json.dumps(dict(owner="Measured"+c.name, parent=c.roots()[1],file=f,
                             bytes=len(self.data[f]),kernelChecked=True,rejectedDetached=True)))
        self.replies["getters"] = "\n".join(getters)+"\n"
        self.bound.w.prior = NS(PROOFS={n:sha256(data).hexdigest() for n,data in self.data.items()},
                                rank=lambda c,rows:self.assertEqual(rows,[c.name]),
                                EXPORT={k:sha256(v.encode()).hexdigest() for k,v in self.replies.items()})
        self.fault = ""

    def functions(self, text):
        rows = list(range(13))
        if "Pair.editA " in text:
            rows[9:] = ["new"] * 4
        if "Pair.editB " in text:
            rows[4] = "new"
        return rows

    def mock_job(self, logs, tag, cwd, args, **extra):
        if cwd.name == "package":
            return self.arm_job(logs, tag, cwd, args, **extra)
        self.calls.append((tag,args))
        now = monotonic_ns()
        cmd = dict(args=args, cwd=str(cwd), env=self.arm.environment() | extra, timeout=240, watch="mock")
        emit(logs/(tag+".cmd"), encode(cmd))
        out = self.tools(tag, cwd, args)
        err = "failed" if self.fault == tag else ""
        emit(logs/(tag+".stdout"), out)
        emit(logs/(tag+".stderr"), err)
        end = monotonic_ns()
        usage = dict(startNs=now, endNs=end, outcome="failed" if err else "passed")
        emit(logs/(tag+".status"), encode(dict(cmd, code=int(bool(err)), elapsedNs=end-now,
             stdout=digest(logs/(tag+".stdout")), stderr=digest(logs/(tag+".stderr")), usage=usage)))
        e.need(not err, "mock failure")
        return out, err

    def tools(self, tag, cwd, args):
        if tag.startswith("write-"):
            f,mod,symbol = args[2],Path(args[3]),args[5]
            i = 'id := "d5"' if symbol == "Pair.editB" else ""
            emit(mod, f"-- Flags flags\n-- Declarations SHA256 abc\n-- {f} SHA256 {digest(cwd/f)}\n"
                      f"def {symbol} : Theseus.Program :=\n{i}\ndef {symbol}_declarations : fake\n")
            return ""
        if tag.startswith("read-"):
            self.assertTrue(Path(args[3]).exists())
            return ""
        if tag.startswith("build-"):
            obj = Path(args[args.index("-o")+1])
            emit(obj, "object:"+digest(cwd/args[-1]))
            if tag=="build-B":
                emit(obj.with_suffix(".ir.sig"),"companion")
            return ""
        if tag=="closure":
            obj = cwd.parent/"objects"
            rows = {"Init":self.sysroot/"Init.olean",
                    "Theseus.Test":self.src/self.arm.LIB/"Theseus/Test.olean"}
            rows.update({p.stem:p for p in obj.glob("*.olean")})
            if self.fault=="shadow":
                rows["Measured"] = rows["Init"]
            if self.fault=="blocked":
                rows["OldGetter"] = rows["Init"]
            return "".join(f"{m}\t{path}\n" for m,path in rows.items())
        if tag.endswith("replay"):
            names = args[2:]
            if self.fault=="replay":
                names = names[:-1]
            return "".join("replaying "+m+"\n" for m in names)
        if args[0]=="lake":
            for rel in self.arm.artifacts(tag):
                if not rel.endswith(".lean"):
                    emit(cwd/rel, "original " + tag)
            lib,ir = cwd/self.arm.LIB,cwd/self.arm.IR
            lean = Path(self.arm.environment()["PATH"].split(":")[0])/"lean"
            raw = trace_fixture.fixture(cwd, tag, lean, "direct")
            if self.fault == "old-import":
                file = ir/(tag+".setup.json")
                changed = read(file)
                changed["importArts"]["OldGetter"] = [["wrong"]]
                file.write_bytes(encode(changed))
            if tag == "EditInputs":
                return raw
            command = trace_fixture.command(cwd, tag, lean)
            out = ""
            c, = [c for c in self.bound.CASES if "Measured"+c.name==tag]
            out += "info: " + json.dumps(dict(schema="theseus.choices/1",ordinals=c.ordinals,
                     attempts=[] if self.fault=="search" else c.rules*len(c.ordinals)))+"\n"
            out += "".join(f"info: '{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                           for name in c.roots())
            rows=[dict(level="trace",message=command),*(dict(level="info",message=tag+".lean:6:3: "+x[6:])
                                                     for x in out.splitlines())]
            file = lib/(tag+".trace")
            file.write_bytes(encode(dict(read(file), log=rows)))
            header = raw.split("trace: " + command, 1)[0]
            if self.fault == "prior-job":
                header = header.replace("[0/6]", "[1/6]")
            return (header + "".join(r["level"]+": "+r["message"]+"\n" for r in rows)
                    +"Build completed successfully (6 jobs).\n")
        self.assertTrue(tag.startswith("export-"))
        leaf = tag.removeprefix("export-")
        if leaf=="getters":
            for side in "AB":
                name = "getter"+side+".dag.json"
                emit(cwd/name,self.data[name])
        else:
            name = leaf.lower()+".dag.json"
            emit(cwd/name, self.data[name] if self.fault!="stale" else b"stale")
            tape = leaf.lower()+".json"
            emit(cwd/tape,(self.base.src.SRC/tape).read_bytes())
        return self.replies[leaf]

    def setup_slot(self, arm, trial=1, case="edit-a", output="fresh"):
        row = next(k for k, arms in e.ARMS.items() if arm in arms)
        r = self.arm.request(row, case, trial, output, arm)
        self.role = r
        self.slot = dict(r,slot=r["key"][5:],lane="serial",condition=None)
        self.owner = dict(r,command=e.key(self.b.bind(self.runroot,self.roster,self.slot)),wave=1)
        self.dir = self.runroot/r["directory"]
        return r

    def execute(self):
        result = self.b.run(self.runroot, self.role)
        self.pin = sha256(encode(result)).hexdigest()
        return result

    def read(self, baseline=None):
        calls = len(self.calls)
        obs = self.b.checked_observation(self.runroot,self.roster,self.slot,self.owner,self.pin,baseline)
        self.assertEqual(len(self.calls),calls)
        return obs

    def test_clean_first_then_warm(self):
        self.setup_slot("clean")
        rec = self.execute()
        first = self.read()
        self.assertEqual([p["mode"] for p in first["preparation"]], ["baseline","clean"])
        self.assertEqual([len(p["stages"]) for p in first["preparation"]], [50,43])
        self.assertFalse((self.dir/"clean/original/MeasuredCount.lean").exists())
        self.assertTrue((self.dir/"clean/original"/self.arm.LIB/"B.ir.sig").exists())
        self.assertEqual(sorted(first["preparation"][0]["exports"]), ["Count","Reset"])
        self.assertEqual(first["preparation"][1]["exports"], {})
        self.setup_slot("warm-lake")
        self.calls.clear()
        self.execute()
        self.assertEqual(self.read(rec["baseline"])["preparation"],[])
        self.assertEqual([t for t,_ in self.calls], ["MeasuredCount","replay"])
        self.setup_slot("warm-reuse")
        self.execute()
        with self.assertRaisesRegex(ValueError, "baseline owner"):
            self.read()
        with self.assertRaisesRegex(ValueError, "different baseline"):
            self.read("0"*64)
        self.read(rec["baseline"])

    def test_alternating_reset(self):
        self.setup_slot("subproof",trial=2,case="edit-b",output="repeat")
        self.execute()
        first=self.read()
        self.assertEqual(first["preparation"][0]["mode"],"baseline")
        self.setup_slot("declaration-only",trial=2,case="edit-b",output="repeat")
        self.execute()
        self.assertEqual(self.read(first["baseline"])["preparation"],[])

    def test_stale_ranked_node(self):
        self.setup_slot("declaration-only")
        self.fault="stale"
        with self.assertRaisesRegex(ValueError, "node identity"):
            self.execute()
        self.assertFalse((self.dir/"baseline/report.json").exists())

    def test_stale_input(self):
        self.setup_slot("declaration-only")
        (self.src/"examples/B.hpp").write_text("changed")
        with self.assertRaisesRegex(ValueError, "unreviewed input"):
            self.b.bind(self.runroot,self.roster,self.slot)

    def test_wrong_slot(self):
        r=self.setup_slot("subproof")
        with self.assertRaisesRegex(ValueError,"first slot"):
            self.b.scope(self.runroot,r,"baseline")
        with self.assertRaisesRegex(ValueError,"noncanonical"):
            self.b.scope(self.runroot,dict(r,directory="../elsewhere"),"clean")

    def test_isolated_lifetime(self):
        self.setup_slot("declaration-only")
        self.execute()
        with self.assertRaises(FileExistsError):
            self.execute()
        self.setup_slot("subproof",output="repeat")
        with self.assertRaisesRegex(ValueError,"indirect file"):
            self.execute()

    def test_import_substitution(self):
        self.setup_slot("declaration-only")
        self.fault="old-import"
        with self.assertRaisesRegex(ValueError,"fresh setup"):
            self.execute()

    def test_wrong_prior_job(self):
        self.setup_slot("declaration-only")
        self.fault = "prior-job"
        with self.assertRaisesRegex(ValueError, "measured build log"):
            self.execute()

    def test_wrong_search(self):
        self.setup_slot("declaration-only")
        self.fault="search"
        with self.assertRaisesRegex(ValueError,"prior search"):
            self.execute()

    def test_unreviewed_replay(self):
        self.setup_slot("declaration-only")
        self.fault="replay"
        with self.assertRaisesRegex(ValueError,"replay support-replay"):
            self.execute()

    def test_shadowing(self):
        self.setup_slot("declaration-only")
        self.fault="shadow"
        with self.assertRaisesRegex(ValueError,"shadowed"):
            self.execute()

    def test_forbidden_import(self):
        self.setup_slot("declaration-only")
        self.fault="blocked"
        with self.assertRaisesRegex(ValueError,"unexpected closure name"):
            self.execute()

    def test_untracked_object(self):
        self.setup_slot("declaration-only")
        self.execute()
        emit(self.dir/"baseline/objects/extra.olean",b"added")
        with self.assertRaisesRegex(ValueError,"inventory"):
            self.read()

    def test_failed_child_is_retained(self):
        self.setup_slot("declaration-only")
        self.fault="read-B"
        with self.assertRaisesRegex(ValueError,"mock failure"):
            self.execute()
        self.assertEqual(read(self.dir/"baseline/logs/read-B.status")["code"],1)
        self.assertFalse((self.dir/"arm").exists())

    def test_wrong_stage(self):
        self.setup_slot("declaration-only")
        self.execute()
        path=self.dir/"baseline/logs/build-B.cmd"
        path.write_bytes(encode(dict(read(path),cwd="/no-prior-project")))
        with self.assertRaisesRegex(ValueError,"command build-B"):
            self.read()

    def test_supervisor_pin(self):
        self.setup_slot("declaration-only")
        self.execute()
        self.pin="0"*64
        with self.assertRaisesRegex(ValueError,"supervisor receipt"):
            self.read()


    def test_foreign_report_and_replay(self):
        self.setup_slot("declaration-only")
        self.execute()
        root=self.dir/"baseline/logs"
        a,b=root/"write-A.status",root/"write-B.status"
        b.write_bytes(a.read_bytes())
        with self.assertRaisesRegex(ValueError,"status write-B"):
            self.read()

    def test_serial_cost(self):
        self.setup_slot("declaration-only")
        self.execute()
        root=self.dir/"baseline/logs"
        x,y=root/"write-A.status",root/"read-A.status"
        raw=read(y)
        raw["usage"]=read(x)["usage"]
        y.write_bytes(encode(raw))
        with self.assertRaisesRegex(ValueError,"serial order"):
            self.read()

    def test_accounting_bridge(self):
        # The two distinct preparatory charges are external to edited-module counters.
        # Mock only the existing counter reducer here. It expects all 100 arm slots.
        self.setup_slot("clean")
        first=self.owner
        self.execute()
        a=self.read()
        self.setup_slot("warm-lake")
        self.execute()
        b=self.read(a["baseline"])
        with patch.object(self.b.reducer,"reduce_series",return_value={"acceptance":False}):
            result=self.b.reduce_series([first,self.owner],[a,b])
            self.assertEqual(result["baselines"],1)
            self.assertEqual([len(x["preparation"]) for x in result["ledger"]],[2,0])
            with self.assertRaisesRegex(ValueError,"wrong preparation accounting"):
                self.b.reduce_series([first,self.owner],[a,dict(b,preparation=a["preparation"])])
            with self.assertRaisesRegex(ValueError,"baseline reassignment"):
                self.b.reduce_series([first,self.owner],[a,dict(b,baseline="changed")])
            with self.assertRaisesRegex(ValueError,"arm overlap"):
                self.b.reduce_series([first,self.owner],[a,dict(b,clock=a["clock"])])


if __name__=="__main__":
    unittest.main()
