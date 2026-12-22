"""Process-free receipt controls. All timings, actors, commands and logs are synthetic."""
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
with patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected launch")):
    import b1_overlap as b


def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((data if isinstance(data, bytes) else b.cov.encode(data)+b"\n"))


def point(ns, cores=8):
    return dict(monotonic_ns=ns, free=2*b.FREE, io=dict(full=dict(avg10=0),some=dict(avg10=0)),
                memory=dict(cpu_slots=cores, swap_in=0, swap_out=0, swap_total_kib=32, swap_free_kib=32,
                            oom=0, psi_some=0, psi_full=0, cgroups={},
                            available_kib=2**24, mem_available_kib=2**24))


class Records(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("process")))
        self.enterContext(patch.object(b, "sources"))
        matrix = dict(rows=[dict(id="overlap", protocol="batch", applications=["a5"], arms=b.ARMS,
            replay=["pilot"], controls=["control"], input="legacy")],
            protocols=dict(batch=dict(lane="A5", order="manifest", repeats=1)),
            cases=dict(a5=dict(cohort="public")))
        self.enterContext(patch.object(b.cov, "policies", return_value=(None, matrix, None)))
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.out = self.root/b.RUN/"trial"
        self.prefix = self.root/"toolchain"
        self.src = dict(commit="a"*40, files={})
        self.commands = b.jobs(self.root, self.src, True)
        self.review = "d"*64
        self.names = {k:["Body"] for k in b.PAIR + ["sample"+str(i) for i in range(21)]}
        self.trials = {}

    def raw(self, tag, n, name, start, end):
        folder = self.out/tag/"jobs"/(name+".0000")
        cmd = dict(argv=["wrapper",str(folder/"result"),"modules"], seconds=540,
                   stdout=str(folder/"worker.log"), env=dict(TMPDIR=str(folder/"tmp"),
                   EPHYRA_REGRESSIONS_DIR=str(folder/"regressions")))
        put(folder/"request.json",cmd)
        log = folder/"result"/"kernel.log"
        put(log,b"replaying Body\n")
        event = dict(pid=20+n, worker=10+n, group=10+n, cmd=["leanchecker","-v","Body"], threads="1",
                     exe=str(self.prefix/"bin/leanchecker"), exit=0, polls=1, log=str(log),
                     start_ns=start, exec_ns=start+2, alive_ns=end-2, end_ns=end)
        put(folder/"children.json",[{},event])
        return dict(event, job=name, batch="a", output=str(folder), identity=b.digest(folder/"request.json"))

    def batch(self, workers, start, dur, overlap=False, pressure=False):
        tag = "pair" if workers == 0 else "workers-"+str(workers)
        names = b.PAIR if not workers else list(self.names)
        folder = self.out/tag
        folder.mkdir(parents=True)
        put(folder/"events/00000000.json", {})
        pre, post = point(start), point(start+dur)
        if pressure:
            post["io"]["some"]["avg10"] = 10
        for when, data in (("before",pre),("after",post)):
            put(self.out/(when+"-"+tag+".json"),data)
        stats = dict(max_running=workers or 2, reports=1, missing_reports=[], attempts=dict(ok=len(names)),
                     throttled=0, reported_elapsed_s=dur/2e9)
        arm = dict(jobs=[dict(job=k, timeout_s=540, mib=3072) for k in names], before=pre, after=post,
                   stats=stats, journal="f"*64, overlap=None)
        if workers:
            arm.update(elapsed_s=dur/1e9, jobs_per_s=23/(dur/1e9))
        if overlap:
            a,b2 = [self.raw(tag,i,k,start+2+i,start+dur-3+i) for i,k in enumerate(b.PAIR)]
            arm["overlap"] = dict(first=a,second=b2,overlap_ns=dur-10)
        self.trials[tag] = arm
        return arm

    def decide(self, chosen=1, stop="resource pressure"):
        proof = next((row["overlap"] for row in self.trials.values() if row["overlap"]),None)
        return b.decision(self.out, dict(selected=chosen, stopped=stop, trials=self.trials,
                          overlap=proof), self.names, self.prefix, 1, 1000)

    def test_fallback(self):
        self.batch(1,10,100,pressure=True)
        self.batch(0,120,60,True)
        result = self.decide()
        self.assertEqual(result["unmeasured"], [2,4,6])
        self.assertEqual(result["witnessArm"], "pair")
        with self.assertRaisesRegex(ValueError,"decision"):
            self.decide(2)
        self.batch(2,190,60,True)
        with self.assertRaisesRegex(ValueError,"exact trials"):
            self.decide()

    def test_early_stop(self):
        self.batch(1,10,100)
        self.batch(2,120,60,True)
        self.batch(4,200,100,True)
        result = self.decide(2,"throughput declined")
        self.assertEqual((result["witnessArm"],result["unmeasured"]), ("workers-2",[6]))
        self.batch(6,400,50,True)
        with self.assertRaises(ValueError):
            self.decide(2,"throughput declined")

    def test_host_limit(self):
        self.batch(1,10,100)
        self.batch(2,120,60,True)
        put(self.out/"before-workers-4.json",point(200,2))
        self.decide(2,"host limit")
        put(self.out/"before-workers-4.json",point(200))
        with self.assertRaisesRegex(ValueError,"unexplained"):
            self.decide(2,"host limit")

    def test_shards(self):
        arm = self.batch(1,10,100,pressure=True)
        self.batch(0,120,60,True)
        saved = deepcopy(arm["jobs"])
        for replacement in (saved[:-1], [*saved[:-1],saved[0]]):
            arm["jobs"] = replacement
            with self.assertRaisesRegex(ValueError,"complete batch"):
                self.decide()

    def test_wrapper_only(self):
        self.batch(1,10,100,pressure=True)
        proof = self.batch(0,120,60,True)["overlap"]
        a, c = proof["first"],proof["second"]
        c["exec_ns"] = a["alive_ns"]
        c["alive_ns"] = c["end_ns"] - 1
        file = Path(c["output"])/"children.json"
        rows = b.read(file)
        rows[1].update(exec_ns=c["exec_ns"], alive_ns=c["alive_ns"])
        put(file,rows)
        with self.assertRaisesRegex(ValueError,"no real overlap"):
            self.decide()

    def test_damaged_witness(self):
        self.batch(1,10,100,pressure=True)
        proof = self.batch(0,120,60,True)["overlap"]
        original = deepcopy(proof)
        for change in [dict(worker=proof["first"]["pid"]), dict(job="other"), dict(batch="other"),
                       dict(exit=1), dict(output=str(self.root)), dict(identity="0"*64), dict(threads="8")]:
            proof["second"] = dict(original["second"], **change)
            with self.assertRaises(ValueError):
                self.decide()
        proof["second"] = original["second"]
        put(Path(proof["first"]["log"]),b"replaying Different\n")
        with self.assertRaisesRegex(ValueError,"raw acknowledgements"):
            self.decide()

    def test_failure(self):
        calls = []
        def failure(spec,out,err):
            calls.append(spec["name"])
            err.write(b"interrupted")
            return 42
        with self.assertRaisesRegex(ValueError,"stage receipt"):
            b.produce(self.root,self.src,self.commands,self.review,0,None,failure)
        self.assertEqual(calls,["controls"])
        self.assertEqual(b.read(self.root/b.RUN/"failed.json")["steps"][0]["exit"],42)
        self.assertFalse((self.root/b.RUN/"receipt.json").exists())
        with self.assertRaises(FileExistsError):
            b.produce(self.root,self.src,self.commands,self.review,0,None,failure)

    def test_review_and_controls(self):
        run, check = self.commands
        self.assertEqual((len(run["keys"]),run["lane"],check["keys"]), (5,"A5",["a5-check"]))
        self.assertIn("--generated", run["argv"])
        self.assertNotIn("--development",check["argv"])
        text = "".join(f"test_{n} ({cls}.test_{n}) ... ok\n" for cls,methods in b.TESTS.items()
                       for n in methods.split()) + "\n" + "-"*70 + "\nRan 10 tests in 0.001s\n\nOK\n"
        b.controls(text)
        with self.assertRaises(ValueError):
            b.controls(text.replace("resource_stop","unreviewed"))
        run["argv"].append("--development")
        with self.assertRaisesRegex(ValueError,"approved pilot jobs"):
            b.produce(self.root,self.src,self.commands,self.review,0,None,None)

    def panel(self):
        root = self.root / b.RUN
        fixtures = root / "fixtures"
        infrastructure = {}
        for name in ("fixtures", "run", "stages", "observe", "test"):
            path = b.PILOT / (name + ".py")
            put(b.w.ROOT / path, b"test")
            pin = b.digest(b.w.ROOT / path)
            infrastructure[str(path)] = pin
            self.src["files"][str(path)] = dict(sha256=pin)
        plan = dict(schema="theseus-replay-pilot-1", point=b.POINT, pair=b.PAIR, slots=b.SLOTS, threads=1,
                    stage_seconds=240, case_seconds=540, fresh_seconds=1800, reserve_mib=3072,
                    minimum_free_bytes=b.FREE, cases=dict(launch=b.GROUPS["launch"].split(),
                    framework=b.FAMILIES,combined=["payment"]))
        ctx = dict(root=str(fixtures),out=str(self.out), revision=self.src["commit"], plan=plan,
                   infrastructure=infrastructure, fixture=dict(receipt=b.key({})),
                   resolver=dict(stats={}),tools=dict(prefix=str(self.prefix)))
        put(self.out/"context.json",ctx)
        self.names = {}
        # Synthetic module symbols preserve the 137-argument denominator.
        remaining = 9
        for group, families in b.GROUPS.items():
            rows = []
            for i, family in enumerate(families.split()):
                leaf = f"{i:03d}-{family}"
                job = group+"."+leaf
                mods = ["Body"]
                if job not in b.PAIR:
                    mods = [f"Claim{i}" for i in range(6 + int(remaining > 0))]
                    remaining -= 1
                self.names[job] = mods
                rows.append(dict(directory=leaf, family=family, point=b.POINT, status="pass", modules=mods,
                                 stages=[{}, dict(command=["leanchecker","-v",*mods])]))
            n = len(rows)
            put(self.out/"reference"/group/"summary.json",
                dict(complete=True, failures=[], planned=n, passed=n, selected=n, rows=rows))
        self.names["combined.payment"] = b.PAYMENT
        put(self.out/"reference/payment/commands.json",[{},dict(command=["leanchecker","-v",*b.PAYMENT])])
        put(self.out/"serial.json",{})
        fresh = self.out/"fresh/checked/summary.json"
        put(fresh,{})
        self.batch(1,10,100,pressure=True)
        pair = self.batch(0,120,60,True)
        put(self.out/"summary.json",dict(cases=23, modules=137, reference={}, trials=self.trials,
            selected=1, stopped="resource pressure", overlap=pair["overlap"],
            aggregate=dict(passed=22,report=b.digest(fresh)),
            recovery=dict(history=dict(begin=5,interrupted=1,ok=4,invalidate=1,pool=2)),
            stages=dict(index=dict(commands=46, arguments=274, commands_by_case=self.names))))

    def test_sequence(self):
        self.enterContext(patch.object(b.w,"ROOT",self.root/"producer"))
        seen = []
        def collect(spec,out,err):
            seen.append(spec["name"])
            if spec["name"] == "controls":
                lines = "".join(f"test_{n} ({cls}.test_{n}) ... ok\n" for cls,methods in b.TESTS.items()
                                for n in methods.split()) + "\n" + "-"*70 + "\nRan 10 tests in 0.1s\n\nOK\n"
                err.write(lines.encode())
            elif spec["name"] == "generate":
                put(self.root/b.RUN/"fixtures/generation.json",{})
            else:
                if spec["name"] == "run":
                    self.panel()
                out.write(b"Validated 23 cases and 137 modules, selected 1 workers, observed 50 ns overlap\n")
            return 0
        args = [self.root,self.src,self.commands,self.review]
        clock = iter([1,2,3,4,5,6,300,301,302,303,304,305]).__next__
        run = b.produce(*args,0,None,collect,clock)
        check = b.produce(*args,1,run,collect,clock)
        self.assertEqual(seen, ["controls","generate","run","check"])
        result = b.check(*args,[run,check])
        self.assertFalse(result["acceptance"])
        self.assertEqual([r["status"] for r in result["arms"]],["observed"]*2+["stopped"]*3)
        with self.assertRaisesRegex(ValueError,"excess downstream"):
            b.check(*args,[run,check],2)
        put(self.out/"reference/payment/commands.json",[])
        with self.assertRaisesRegex(ValueError,"pilot receipt"):
            b.check(*args,[run,check])


class Review(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("process")))
        import test_b1_coverage as fixture
        f = fixture.Coverage
        self.addCleanup(f.doClassCleanups)
        f.setUpClass()
        self.enterContext(patch.object(b.cov, "policies", return_value=f.policy))
        self.src = deepcopy(f.source)
        for p in b.inputs():
            self.src["files"][str(p)] = dict(sha256=b.digest(b.w.ROOT/p))
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.commands = b.jobs(self.root, self.src, fresh=True)
        self.paths = f.paths
        self.write = fixture.write
        self.lock = deepcopy(f.lock)
        self.plan = deepcopy(f.plan)
        self.lock["snapshot"] = self.write(f.paths[1], dict(schema="theseus.b1-source/1",
            kind="git-objects", source=self.src, count=len(self.src["files"]), checks={},
            sourceSha256=b.cov.digest(b.cov.encode(self.src)+b"\n")))
        for cmd in self.commands:
            stage, = [s for s in self.plan["stages"] if s["jobs"][0]["keys"] == cmd["keys"]]
            stage["jobs"] = [deepcopy(cmd)]

    def submit(self):
        self.lock["plan"] = self.write(self.paths[2], self.plan)
        return (*self.paths, self.write(self.paths[3], self.lock), self.root)

    def test_complete_review(self):
        args = self.submit()
        self.assertEqual(b.approved(*args), (self.src,self.commands))
        with patch.object(b,"check") as reader:
            b.reviewed(*args, ["first","second"])
            reader.assert_called_once_with(self.root, self.src, self.commands, args[-2],
                                           ["first","second"], ceiling=self.lock["ceiling"])

    def test_resealed_invocation(self):
        target, = [s["jobs"][0] for s in self.plan["stages"] if s["jobs"][0]["keys"] == [b.CHECK]]
        target["argv"][-2] = "--development"
        with self.assertRaisesRegex(ValueError, "reviewed pilot command"):
            b.approved(*self.submit())

    def test_reader_identity(self):
        self.src["files"][str(b.SELF)]["sha256"] = "a"*64
        with self.assertRaisesRegex(ValueError, "overlap reader"):
            b.jobs(self.root, self.src)


if __name__ == "__main__":
    unittest.main()
