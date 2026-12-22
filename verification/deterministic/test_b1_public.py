"""Synthetic gates, logs and objects. No project plan, launcher, subprocess or replay."""
from contextlib import nullcontext
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
with patch.object(subprocess, "Popen", side_effect=AssertionError("launch")):
    import b1_public as b
from b1_public import c, driver, digest, phases, key

def write(file, data):
    file.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n")
    return digest(file)


class Public(unittest.TestCase):
    def mock(self, target, attribute, **kwargs):
        guard = patch.object(target, attribute, **kwargs)
        self.addCleanup(guard.stop)
        return guard.start()

    def setUp(self):
        self.mock(subprocess, "Popen", side_effect=AssertionError("process"))
        self.mock(driver.replay, "execute", side_effect=AssertionError("generator"))
        self.mock(driver, "job", side_effect=AssertionError("mutable driver"))
        self.mock(driver, "context", side_effect=AssertionError("tool discovery"))
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = root = Path(tmp.name)
        files = {}
        for p in (b.SELF, b.SELECTOR, b.BASE+"matrix/check.py", b.BASE+"pair/generate.py", b.b1_registry.SELF):
            files[p] = dict(sha256=digest(Path(b.__file__) if p == b.SELF else c.ROOT / p))
        self.src = dict(commit="1"*40, tree="2"*40, files=files)
        for attr, fn in [("PARTIAL","src.hpp"),("LIBRARY","Input.lean")]:
            path = root / fn
            path.write_text("fixture "+attr)
            self.mock(phases, attr, new=str(path))
            files[str(path)] = dict(sha256=digest(path))
        self.mock(phases, "JOBS", new={"alpha":(3,), "beta":(4,), "finite":(12,)})
        self.mock(phases, "select", side_effect=lambda n, name, internal:
            dict(driverRoot=name.title(), required=["Guard"], rows=["sample"]) if internal else
            dict(argv=[c.BINARY,"import",phases.PARTIAL,phases.LIBRARY,"--name",
                       "Theseus.Tests.JointPartial.program","--library","--declarations"]))
        self.mock(phases, "register", side_effect=lambda name: nullcontext(self.case(name)))
        self.mock(c, "manifest", side_effect=lambda names: dict(schema=1,revision=key(files),
            selection=names,complete=False,cases={names[0]:self.case(names[0])},
            files={p:f["sha256"] for p,f in files.items() if p.startswith(str(root))}))
        self.system = dict(roots=[], tools={})
        for tool in ["lean","lake","checker","importer","clang"]:
            path = root/tool
            path.write_text("fake "+tool)
            self.system["tools"][tool] = dict(path=str(path),sha256=digest(path))
        self.entries = b.specs(self.src, ["alpha","beta"])
        self.request = b.proposal(root, self.src, self.entries)
        self.jobs = self.request["jobs"]
        self.routes = {"registry":dict(wave=1)}
        self.obs = {}
        for i,(name,j) in enumerate(self.jobs.items(),2):
            k, = j["keys"]
            self.routes[k] = dict(kind="driver", output=j["output"], ordinal=0, command=key(j), wave=i)
            folder = root / j["output"]
            folder.mkdir()
            (folder / "stderr").touch()
            before = dict(registry="r"*64)
            raw = dict(schema=b.SCHEMA, review="p"*64, command=key(j), cwd=str(c.ROOT), before=before,
                       startNs=10*i*10**9, endNs=(10*i+8)*10**9, exit=0, stderr=digest(folder/"stderr"))
            if name == b.PARTIAL:
                (folder/"stdout").write_text(f"Checked {phases.PARTIAL} as Theseus.Tests.JointPartial.program in {phases.LIBRARY}\n")
            else:
                dep = self.jobs[b.PARTIAL]["keys"][0]
                before[dep] = self.obs[dep]
                self.evidence(folder,name,raw)
            self.obs[k] = write(folder/"receipt.json", dict(raw, stdout=digest(folder/"stdout")))

    def case(self, name):
        n = name.title()
        graph = {m:dict(compile=True, path=m+".lean", base=".", imports=imps)
                 for m,imps in [("Guard",["Init"]),(n,["Guard"])]}
        return dict(root=n,order=list(graph),graph=graph,native={})

    def evidence(self, folder, name, raw):
        spec = self.entries[name]
        trial = folder/"trial"
        attempt = trial/"jobs"/(name+".0000")
        objects = attempt/"objects"
        objects.mkdir(parents=True)
        (trial/"events").mkdir()
        (trial/"lock").touch()
        (attempt/"translations").mkdir()
        ctx = dict(spec["manifest"], project=str(c.ROOT), directory=str(trial),
                   limits=spec["limits"], system=self.system, pins={})
        raw["manifest"] = write(trial/"manifest.json", ctx)
        case = ctx["cases"][name]
        write(attempt/"environment.json", driver.replay.environments(attempt, case, self.system, True))
        mods = case["order"]
        logs = dict(objects=[f"{m}\t{objects}/{m}.olean\t4\t{' '.join(case['graph'][m]['imports'])}" for m in mods],
                    closure=[f"{m}\t{objects}/{m}.olean" for m in mods],
                    replay=["replaying "+m for m in mods], fresh=["replaying "+mods[-1]+" with --fresh"])
        for tag,argv,target in driver.replay.commands(attempt,case,self.system,True):
            log = attempt / (tag+".log")
            log.write_text("".join(s+"\n" for s in logs.get(tag,[])))
            if target:
                Path(target).write_text("fictional object "+tag)
            write(attempt/(tag+".json"), dict(command=argv,status=0,wall_s=1.0,peak_kib=3,
               before=None, after=digest(Path(target)) if target else None, log=log.name, log_sha256=digest(log)))
        result = driver.replay.verify(attempt,case,ctx)
        base = dict(name=name,index=0,identity=key(dict(context=key(ctx),case=name,stage=key(case))))
        seal = dict(base,result=result,seal=driver.Snapshot.snapshot(attempt))
        begin = dict(kind="begin",prev=key(ctx),time_ns=100,data=base)
        ok = dict(kind="ok",prev=key(begin),time_ns=200,data=seal)
        write(trial/"events"/"00000000.json",begin)
        write(trial/"events"/"00000001.json",ok)
        index = driver.index(ctx,driver.Journal(trial,ctx,driver.Snapshot),[dict(case=name,trial=0,receipt=key(seal),
                path=str(attempt),modules=mods,fresh=True,constants=8,stages=len(result["stages"]),
                elapsed_s=float(len(result["stages"])),peak_kib=3,closure=key(result["closure"]))])
        raw["index"] = write(trial/"index.json", index)
        write(folder/"stdout", dict(phase=spec["phase"], job=name, credit=False, result=index))

    def check(self):
        b.routes(self.request, self.request, self.routes)
        return b.inspect(self.out,self.entries,self.jobs,"p"*64,self.obs,self.system,"r"*64,18)

    def mutate(self, name, **updates):
        job = self.jobs[name]
        path = self.out/job["output"]/"receipt.json"
        self.obs[job["keys"][0]] = write(path,dict(b.read(path),**updates))

    def test_closed(self):
        self.assertEqual(list(self.entries),[b.PARTIAL,"alpha","beta"])
        self.assertFalse(self.check()["acceptance"])
        with self.assertRaises(ValueError):
            b.proposal(self.out,self.src,self.entries)

    def test_recheck(self):
        # Only replace the independent scheduler's response. The adapter must derive
        # every job and every index again from the selected synthetic roots.
        self.mock(b.coverage,"check",return_value=dict(final=list(self.routes.items())))
        root = self.out
        snap = write(root/"snapshot",dict(source=self.src))
        command = [sys.executable, "-IB", b.b1_registry.SELF, "run", str(root / "registry"), "fixture",
                   "--plan-sha256", snap, "--expected-sha256", "a"*64]
        reg = dict(keys=["registry"], argv=command)
        plan = write(root/"plan",dict(stages=[dict(jobs=[reg])]))
        review = write(root/"review",dict(self.request, snapshot=snap, plan=plan))
        tools = {str(Path(sys.executable).resolve()):digest(Path(sys.executable).resolve())}
        for t in self.system["tools"].values():
            tools[t["path"]] = t["sha256"]
        self.routes["registry"]["output"] = "registry"
        (root/"registry").mkdir()
        pin = write(root/"registry"/"receipt.json",dict(revision=self.src["commit"],tree=self.src["tree"],
            planSha256=snap,exit=0,end=18,context=dict(build=dict(tools=tools)),review="fixture",expectedSha256="a"*64))
        observer = self.mock(b.b1_registry, "stage", return_value=pin)
        self.mutate(b.PARTIAL,review=review,before=dict(registry=pin))
        for n in ("alpha","beta"):
            self.mutate(n,review=review,before={"registry":pin,"new/public-3-partial-source":
                        self.obs["new/public-3-partial-source"]})
        def verdict():
            return b.check(None,root/"snapshot",root/"plan",root/"review",review,root,["alpha","beta"],
                           self.obs,self.system,pin)
        self.assertEqual(verdict()["observations"], self.obs)
        observer.assert_called_once_with(root/"registry", Path("fixture"), snap, "a"*64, pin)
        observer.return_value = "0"*64
        with self.assertRaisesRegex(ValueError, "registry proof"):
            verdict()
        observer.return_value = pin
        self.system["roots"] = ["/other"]
        with self.assertRaisesRegex(ValueError,"development context"):
            verdict()

    def test_missing_result_never_launches(self):
        file = self.out/"public-3-alpha"/"trial"/"events"/"00000001.json"
        event = b.read(file)
        event["data"]["result"] = None
        write(file, event)
        with self.assertRaisesRegex(ValueError, "missing outcome"):
            self.check()

    def test_resealed_resource_edits(self):
        trial = self.out/"public-3-alpha"/"trial"
        path = trial/"jobs"/"alpha.0000"
        done = trial/"events"/"00000001.json"
        original = b.read(done)
        row = original["data"]["result"]["stages"][0]
        record = path/(row["log"].removesuffix(".log")+".json")
        for changes, diagnostic in [(dict(peak_kib=True), "child resources"),
                                    (dict(peak_kib=6144*1024+1), "child resources"),
                                    (dict(wall_s=600.5), "child resources"),
                                    (dict(status=False), "child exit type"),
                                    (dict(hidden=1), "schema fields")]:
            with self.subTest(changes=changes):
                event = deepcopy(original)
                altered = dict(row, **changes)
                write(record, altered)
                event["data"]["result"]["stages"][0] = altered
                event["data"]["seal"] = driver.Snapshot.snapshot(path)
                write(done, event)
                with self.assertRaisesRegex(ValueError, diagnostic):
                    self.check()

    def test_short_outer_interval(self):
        self.mutate("alpha", endNs=30*10**9+1)
        with self.assertRaisesRegex(ValueError, "child intervals"):
            self.check()

    def test_wrong_scope(self):
        for names in ([], ["alpha","alpha"],["finite"],["unknown"]):
            with self.assertRaises(ValueError):
                b.specs(self.src, names)

    def test_static(self):
        r = deepcopy(self.routes)
        r.pop("new/public-4-beta")
        with self.assertRaises(ValueError):
            b.routes(self.request,self.request,r)
        for keyname,bad in [("kind","additional"),("wave",2),("output","wrong"),("command","wrong")]:
            r = deepcopy(self.routes)
            r["new/public-3-alpha"][keyname] = bad
            with self.assertRaises(ValueError):
                b.routes(self.request,self.request,r)
        submitted = deepcopy(self.request)
        submitted["requires"].pop()
        with self.assertRaises(ValueError):
            b.routes(self.request, submitted, self.routes)

    def test_missing_observation(self):
        self.obs.pop("new/public-3-partial-source")
        with self.assertRaises(ValueError):
            self.check()

    def test_stale_translation(self):
        Path(phases.PARTIAL).write_text("changed")
        with self.assertRaises(ValueError):
            self.check()

    def test_receipt(self):
        for changes in [dict(exit=False),dict(exit=1),dict(exit=0,startNs=22*10**9),dict(startNs=30*10**9,before={})]:
            self.mutate("alpha",**changes)
            with self.assertRaises(ValueError):
                self.check()

    def test_status_only(self):
        f = self.out/"public-3-alpha"/"stdout"
        f.write_text('{"status":"ok"}')
        self.mutate("alpha",stdout=digest(f))
        with self.assertRaises(ValueError):
            self.check()

    def test_forged_dependency(self):
        trial = self.out/"public-3-alpha"/"trial"
        root = trial/"jobs"/"alpha.0000"
        log = root/"replay.log"
        log.write_text("replaying Alpha\n")
        raw = b.read(root/"replay.json")
        write(root/"replay.json",dict(raw,log_sha256=digest(log)))
        done = trial/"events"/"00000001.json"
        event = b.read(done)
        event["data"]["seal"] = driver.Snapshot.snapshot(root)
        write(done,event)
        with self.assertRaisesRegex(ValueError,"leanchecker output"):
            self.check()


class Registered(unittest.TestCase):
    def test_current_sources(self):
        # Exercise the actual imports. This local input dictionary is not a B1 snapshot.
        with patch.object(subprocess, "Popen", side_effect=AssertionError("process")), \
                tempfile.TemporaryDirectory() as tmp:
            pins = {}
            names = [name for name, spec in phases.JOBS.items() if 1 <= spec[0] <= 11]
            for name in names:
                with phases.register(name):
                    pins.update(c.manifest([name])["files"])
            for path in [b.SELF, b.SELECTOR, b.BASE+"matrix/check.py", b.BASE+"pair/generate.py",
                         b.b1_registry.SELF]:
                pins[path] = digest(c.ROOT / path)
            source = dict(commit="1"*40, tree="2"*40, files={p:dict(sha256=v) for p,v in pins.items()})
            specs = b.specs(source, names)
            expected = b.proposal(Path(tmp), source, specs)
            jobs = expected["jobs"]
            self.assertEqual(list(n for n in jobs if n != b.PARTIAL), names)
            self.assertEqual(len(jobs), 62)
            self.assertEqual(sum(len(s.get("stages", [])) for s in specs.values()), 1971)
            self.assertEqual(sorted(n for n,s in specs.items() if s.get("partial")),
                             ["agreement", "explicit", "joint", "manual", "owned-progress",
                              "partial-combinations", "physical", "physical-scan", "separate"])
            actual = {"registry":dict(wave=1)}
            for i, job in enumerate(jobs.values(), 2):
                k, = job["keys"]
                actual[k] = dict(kind="driver", wave=i, output=job["output"], ordinal=0, command=key(job))
            b.routes(expected, expected, actual)


if __name__ == "__main__":
    unittest.main()
