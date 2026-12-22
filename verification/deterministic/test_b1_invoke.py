"""Synthetic controls for the ten-slot adapter. No proof or audit process is launched."""
from copy import deepcopy
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import b1_invoke as b

REVIEW = "a"*64
OBJECT = b"olean\x04\x014.37.1\0example"
KEYS_DIGEST = "2af1ae485acebcd56ca86c61ab3ebf1b2f4792b523837ac74175f9992ff63321"
MATRIX = b.c.read(b.w.ROOT / b.BASE / "matrix/plan.json")
MATRIX["rows"] = [r for r in MATRIX["rows"] if r["id"] == "invoke"]


def put(path, data=b""):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return b.digest(path)


def write(path, value):
    return put(path, b.coverage.encode(value))


class Adapter(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("no commands")))
        self.root = root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.src = dict(commit="c"*40)
        self.enterContext(patch.object(b.coverage, "policies", return_value=(None, MATRIX, None)))
        self.enterContext(patch.object(b.w, "ROOT", root / "synthetic-source"))
        self.enterContext(patch.object(b.w, "environment", return_value={"LEAN_NUM_THREADS": "1"}))
        self.enterContext(patch.object(b, "frozen"))
        self.slots = list(b.coverage.slots(MATRIX, []))
        self.prep = {"erase": dict(at=5, roots=[str(root / "arrays")]),
                     "combined": dict(at=5, roots=[str(root / "pair")])}
        for module in b.a.INSTALL_AB:
            put(root / "pair" / (module + ".olean"), OBJECT)
        put(root / "arrays/EraseInput.olean", OBJECT)
        self.enterContext(patch.object(b.c, "default_prefix", return_value=root))
        self.enterContext(patch.object(b.c, "search_roots", return_value=[root / str(i) for i in range(5)]))
        self.job = b.bind(root, self.src, self.slots, self.prep, True)
        self.overlay_pins = b.overlays(self.prep)
        self.f = root / self.job["output"]

    def fake_arm(self, case, arm, report, search):
        path = self.f / "jobs" / case / arm
        targets = b.modules(case)
        outer = []
        for mod in [*targets, "replay"]:
            phase = b.role(case, mod)
            message, export = "", False
            if mod == "replay":
                cmd, args = "leanchecker", ["-v", *targets]
                message = "".join(f"replaying {n}\n" for n in targets)
            else:
                rel = mod.replace(".", "/")
                src, obj = rel + ".lean", rel + ".olean"
                put(path / src, b"source")
                put(b.w.ROOT / src, b"source")
                put(path / obj, OBJECT)
                cmd, args = "lean", ["-j1", "-R", str(path), "-o", str(path / obj), str(path / src)]
                if phase == "audit":
                    message = "".join("matched " + b.a.root(case) + part + "\n"
                                      for w in b.a.JOBS[case][1] for part in b.a.parts(case,w) if part != "selected")
                if phase in ("worker", "installer"):
                    w = mod.removeprefix(b.a.PREFIX)
                    roles = {b.a.root(case) + p: {} for p in b.a.parts(case,w)}
                    report["arms"][arm + "-" + w] = dict(claims=roles)
                    providers = b.a.PROVIDERS[case] if phase == "installer" else []
                    report["workers"][w] = dict(providers=providers, dependencyDigest="f"*64, line=3,
                                                declarationSource=["fixture"])
                    export = arm == "invoke"
                    if providers:
                        message = b.coverage.encode(providers).decode() + "\n"
            ms = 2 if arm == "explicit" else 1
            status = dict(cmd=cmd, args=args, exit=0, elapsedMs=ms,
                          env=[["LEAN_NUM_THREADS","1"], ["LEAN_PATH",":".join([str(path), *search])],
                               ["THESEUS_INVOKE_EXPORT",str(int(export))]])
            write(path / (mod + ".json"), status)
            put(path / (mod + ".log"), message.encode())
            put(path / (mod + ".stderr"))
            outer.append(f"{mod} {ms} ms, exit 0")
        return outer

    def pair(self, case, search):
        _, level, _, answer, selection, _, _ = b.a.CASES[case]
        report = dict(arms={}, workers={}, profile=dict(name=case, **{"class":level}, key=selection, answer=answer))
        outer = []
        for arm in ("invoke", "explicit"):
            outer.extend(self.fake_arm(case, arm, report, search))
        status = dict(id=case, schema="theseus.invoke-checked/1", residuals=0, proof="checked",
                      replay=["invoke/replay.json","explicit/replay.json"])
        write(self.f / "jobs" / case / "checked.json", status)
        outer.append(b.coverage.encode(status).decode())
        put(self.f / (case + ".stdout"), ("\n".join(outer) + "\n").encode())
        return report

    def fixture(self):
        searches = b.paths(self.prep)
        self.graph = dict(cases={j:self.pair(j, searches[j]) for j in b.CASES},
                          roles=dict(invoke=47, explicit=47), opaqueControl=dict(path=["bad","private","old"]))
        self.audit = self.enterContext(patch.object(b.a,"audit", return_value=self.graph))
        path = self.f / "records"
        write(path / "jobs.json", {j:str(self.f/"jobs"/j) for j in b.CASES})
        put(path / "RegistrationProbe.olean", OBJECT)
        labels = [arm+"-"+w for j in b.CASES for arm in b.a.ARMS for w in b.a.JOBS[j][1]] + ["fixture","control"]
        for tag in labels:
            write(path / (tag+".json"), dict(args=[],cwd="fixture",LEAN_PATH="",source="",elapsedNs=1,
                                             exit=0,compiler="",output=""))
            for suffix in (".jsonl",".stderr",".lean"):
                put(path / (tag+suffix))
        put(self.f / "probe.stdout", "".join(n + " 0 records\n" for n in labels).encode())
        write(self.f / "surface.json", self.graph)
        put(self.f / "audit.stdout",
            b"Audited five invocation pairs, 47 roles per arm, 16 import graphs and the opaque control\n")
        put(self.f / "tests.stdout", b"""rejected bad -> private -> old
rejected shadowed worker payload
rejected changed active labels
rejected dispatch precedence
rejected application barrier
rejected unexpected handwritten or missing declaration
rejected InvokeCases.Unique.caller uses forbidden input
rejected changed type or value dependencies
rejected InvokeCases.CombinedAB.caller uses forbidden input
rejected provider in open imports
""")
        self.steps = []
        for i, spec in enumerate(b.steps(self.f, self.prep), 1):
            put(self.f / (spec["name"]+".stderr"))
            self.steps.append(dict(**spec, startNs=i*10**9, endNs=(i+1)*10**9, exit=0))
        self.seal()

    def seal(self):
        for row in self.steps:
            for stream in ("stdout","stderr"):
                row[stream] = b.digest(self.f / (row["name"]+"."+stream))
        self.receipt = b.seal(self.f, self.job, REVIEW, self.prep, 1, 10**10, self.steps)
        self.pin()

    def pin(self):
        self.before = {k:self.receipt[k] for k in ("command","startNs","endNs","exit")}
        self.before["sha256"] = write(self.f/"receipt.json", self.receipt)

    def verify(self):
        return b.check(self.root, self.src, self.slots, self.job, self.prep, REVIEW, self.before, self.overlay_pins)

    def test_producer(self):
        self.fixture()
        source = self.root / "fixture"
        self.f.rename(source)
        visits = []
        def invoke(step, stdout, stderr):
            name = step["name"]
            self.assertEqual(step["cwd"], str(b.w.ROOT))
            visits.append(name)
            if name in b.CASES:
                shutil.copytree(source/"jobs"/name, self.f/"jobs"/name)
            if name == "probe":
                shutil.copytree(source/"records", self.f/"records")
            if name == "audit":
                shutil.copyfile(source/"surface.json", self.f/"surface.json")
            stdout.write((source/(name+".stdout")).read_bytes())
            return 0
        ticks = iter(range(10**9, 30*10**9, 10**9))
        self.before = b.produce(self.root, self.src, self.slots, self.job, self.prep, REVIEW,
                                self.overlay_pins, invoke, lambda: next(ticks))
        self.assertEqual(visits, [*b.CASES, "probe", "audit", "tests"])
        self.assertEqual(len(self.verify()["rows"]), 10)
        with self.assertRaisesRegex(ValueError, "reused invocation directory"):
            b.produce(self.root, self.src, self.slots, self.job, self.prep, REVIEW,
                      self.overlay_pins, invoke)

    def test_unrequested_installer_excluded(self):
        put(self.root/"pair"/"CombinedDeclare.olean", OBJECT)
        with self.assertRaisesRegex(ValueError, "unexpected combined support"):
            b.paths(self.prep)

    def test_declared_binding_replaces_old_constructor(self):
        target = self.root/"pair"/"PairedBinding.olean"
        target.rename(self.root/"pair"/"CombinedDeclare.olean")
        with self.assertRaisesRegex(ValueError, "missing or shadowed PairedBinding"):
            b.paths(self.prep)

    def test_preparation_pins(self):
        self.fixture()
        put(self.root/"pair"/"PairedBinding.olean", OBJECT+b"extra")
        self.seal()
        with self.assertRaisesRegex(ValueError, "authorized preparations"):
            self.verify()

    def test_failure(self):
        def fail(*args):
            return 4
        with self.assertRaisesRegex(ValueError, "failed invocation child award"):
            b.produce(self.root, self.src, self.slots, self.job, self.prep, REVIEW,
                      self.overlay_pins, fail)
        self.assertFalse((self.f/"receipt.json").exists())
        self.assertEqual(b.c.read(self.f/"failed.json")["steps"][0]["exit"], 4)

    def test_pairing_and_costs(self):
        self.fixture()
        result = self.verify()
        self.assertEqual(b.key([r["key"] for r in result["rows"]]), KEYS_DIGEST)
        self.assertEqual([r["normal"] for r in result["rows"]], [42,42,17,17,0,0,20,20,7,7])
        self.assertEqual([r["totalMs"] for r in result["workerOrder"]], [6,12,6,12,8,16,8,16,11,22])
        self.assertEqual([r["worker"] for r in result["workerOrder"]],
                         [result["rows"][i]["worker"] for i in [1,0,3,2,5,4,7,6,9,8]])
        self.assertFalse(result["acceptance"])
        self.audit.assert_called_once_with(self.f/"records")

    def test_no_promotion(self):
        all_slots = list(b.coverage.slots(MATRIX, ["invoke"]))
        self.assertEqual(b.key(b.group(all_slots[:10])), KEYS_DIGEST)
        paired = all_slots[10:]
        self.assertEqual(len(paired), 100)
        self.assertEqual({s["lane"] for s in paired}, {"serial"})
        self.assertEqual([s["arm"] for s in paired[:8:2]],
                         ["explicit-file","one-invocation","one-invocation","explicit-file"])
        for invalid in [all_slots, paired[:10], [s for s in paired if s["output"]=="fresh" and s["trial"]==1],
                        [*all_slots[:9], paired[0]], self.slots[::-1]]:
            with self.assertRaises(ValueError):
                b.group(invalid)

    def test_promoted_barriers(self):
        slots = list(b.coverage.slots(MATRIX, ["invoke"]))
        routes = {}
        for i, s in enumerate(slots):
            routes["slot/"+s["slot"]] = dict(kind="driver", wave=10 if i < 10 else i+1, ordinal=i if i < 10 else 0,
                                             output=self.job["output"] if i < 10 else str(i),
                                             command=b.key(self.job) if i < 10 else b.key(i))
        b.routes(slots, self.job, routes)
        routes["slot/"+slots[11]["slot"]]["wave"] = 11
        with self.assertRaisesRegex(ValueError, "independent and serial"):
            b.routes(slots, self.job, routes)
        routes["slot/"+slots[11]["slot"]]["wave"] = 12
        routes["slot/"+slots[1]["slot"]]["ordinal"] = 0
        with self.assertRaisesRegex(ValueError, "invocation route"):
            b.routes(slots, self.job, routes)

    def test_bad_install_or_replay(self):
        self.fixture()
        path = self.f / "jobs/combined/invoke/tests.framework.invoke.InstallScopeCombined.json"
        row = b.c.read(path)
        original = deepcopy(row)
        for update in [dict(exit=False), dict(args=["wrong"]), dict(elapsedMs=True), dict(env=[])]:
            write(path, dict(original, **update))
            self.seal()
            with self.assertRaisesRegex(ValueError, "inner invocation|child clock"):
                self.verify()
        write(path, original)
        put(self.f/"jobs/combined/explicit/replay.log", b"replaying wrong\n")
        self.seal()
        with self.assertRaisesRegex(ValueError, "replay acknowledgements"):
            self.verify()

    def test_drift_and_residual(self):
        self.fixture()
        path = self.f/"jobs/award/checked.json"
        row = b.c.read(path)
        for change in [dict(id="erase"),dict(residuals=1),dict(residuals=False)]:
            write(path, dict(row,**change))
            self.seal()
            with self.assertRaisesRegex(ValueError,"launcher success"):
                self.verify()
        write(path,row)
        self.graph["cases"]["award"]["profile"]["answer"] = 0
        write(self.f/"surface.json",self.graph)
        self.seal()
        with self.assertRaisesRegex(ValueError,"role profile"):
            self.verify()

    def test_raw_controller(self):
        self.fixture()
        for change in [dict(startNs=1),dict(exit=False),dict(argv=["replacement"]),dict(name="combined")]:
            row = self.receipt["steps"][2]
            saved = row.copy()
            row.update(change)
            self.pin()
            with self.assertRaises(ValueError):
                self.verify()
            self.receipt["steps"][2] = saved

    def test_missing_role(self):
        self.fixture()
        del self.graph["cases"]["combined"]["arms"]["invoke-ScopeCombined"]["claims"]["InvokeCases.CombinedAB.caller"]
        write(self.f/"surface.json",self.graph)
        self.seal()
        with self.assertRaisesRegex(ValueError,"arm roles"):
            self.verify()

    def test_indirect_graph(self):
        self.fixture()
        put(self.f/"records/invoke-Award.jsonl", b'["module","/outside",[]]\n')
        self.seal()
        with self.assertRaisesRegex(ValueError,"unsafe module"):
            self.verify()
        self.audit.assert_not_called()


class Approval(unittest.TestCase):
    def test_approved(self):
        import test_b1_coverage as schedule
        f = schedule.Coverage
        f.setUpClass()
        self.addCleanup(f.doClassCleanups)
        root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("launch")))
        self.enterContext(patch.object(b.coverage, "policies", return_value=f.policy))
        self.enterContext(patch.object(b.w, "environment", return_value={"LEAN_NUM_THREADS":"1"}))
        src = deepcopy(f.source)
        for p in b.inputs():
            src["files"][str(p)] = dict(sha256=b.digest(b.w.ROOT/p))
        slots = [f.args[0][k] for k in f.series["invoke"]]
        release, snapshot, plan, review = f.paths
        lock, proposed = deepcopy((f.lock, f.plan))
        lock["snapshot"] = schedule.write(snapshot, dict(schema="theseus.b1-source/1",
            kind="git-objects", source=src, count=len(src["files"]), checks={},
            sourceSha256=b.coverage.digest(b.coverage.encode(src) + b"\n")))
        layout = {n:dict(at=4, roots=[str(root/n)]) for n in ("erase","combined")}
        command = b.bind(root,src,slots,layout,True)
        job, = [j for stage in proposed["stages"] for j in stage["jobs"] if j["keys"] == f.series["invoke"]]
        job.update(command)
        def approve():
            lock["plan"] = schedule.write(plan, proposed)
            pin = schedule.write(review, lock)
            return b.approved(release, snapshot, plan, review, pin, root, layout)
        self.assertEqual(approve(), (src, slots, command))
        job["argv"] = ["other"]
        with self.assertRaisesRegex(ValueError, "invocation route"):
            approve()
        layout["combined"]["roots"] = layout["erase"]["roots"]
        with self.assertRaisesRegex(ValueError, "overlapping preparations"):
            b.bind(root,src,slots,layout)


if __name__ == "__main__":
    unittest.main()
