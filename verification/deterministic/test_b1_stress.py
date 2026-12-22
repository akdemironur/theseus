"""Static public recipes and synthetic command records. No child processes."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace as NS
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
try:
    import b1_stress as s
    import b1_coverage as coverage
    import b1_checkpoint_join as cp
    import b1_complete as complete
finally:
    sys.path.pop(0)

ROOT = Path("/virtual-stress")
SRC = {"commit":"d"*40}
REVIEW = "e"*64
HEAD = b"olean\x04\x014.37.1\0"
HEADER = "input.hpp"
RULES = ["plan","operation","client","link","adequacy","witness"]
SCOPE = ("stress-calls", "stress-live", "stress-branches", "stress-prefix")


def sample(extra=None):
    rows = {"unrelated":dict(row="another")}
    for row,case in zip(SCOPE,("queue","queue","branches","failed-body")):
        for profile in (["compare","paired"] if extra==row else ["compare"]):
            for size in (1,2,4,8,16):
                for i in range(1,2 if profile=="compare" else 6):
                    for j,method in enumerate(("eager","lazy") if i%2 else ("lazy","eager")):
                        for out in ("fresh","repeat"):
                            item = dict(row=row,case=case,history=None,edit=None,size=size,trial=i,
                                        protocol=profile,arm=method,order=j,output=out)
                            h = s.key(item)
                            rows["slot/"+h] = dict(item,slot=h,lane="serial",condition=None,
                                    controls=["proof:wrong-result","audit:missing-expected-root"],replay=RULES)
    return rows


class Public(unittest.TestCase):
    def test_full_recipe_table(self):
        self.enterContext(patch.object(subprocess,"Popen",side_effect=AssertionError("no child")))
        root = Path(self.enterContext(TemporaryDirectory()))
        src = dict(commit="e"*40,files={p:dict(sha256=s.digest(s.ROOT/p)) for p in s.sources()})
        _, matrix, panel = coverage.policies()
        slots,_ = coverage.inventory(matrix,panel,[])
        jobs = s.jobs(root,src,slots)
        self.assertEqual(len(jobs),80)
        self.assertEqual(len({s.key([j["argv"],j["env"]]) for j in jobs}),80)
        tools = {ax:s.engines(ax,src) for ax in s.AXES}
        cases, measurements, comparisons = {}, 0, 0
        for index,j in enumerate(jobs):
            k, = j["keys"]
            row = slots[k]
            ax = row["row"][7:]
            a = tools[ax]
            p = s.prepare(row,a)
            identity = (ax,p.n,p.arm)
            self.assertEqual(cases.setdefault(identity,p.recipe),p.recipe)
            folder = root/j["output"]
            reference = None
            if row["order"]:
                other = slots[jobs[index-2]["keys"][0]]
                s.mate(row,other)
                reference = root/s.bind(root,src,other)["output"]/"work"
            seq = list(s.steps(folder,j,p,a,reference))
            measurements += len(seq)
            anchor, = [t for t in seq if t["name"]=="kernel"]
            self.assertEqual(anchor["argv"][5:],j["argv"])
            self.assertEqual(anchor["env"],j["env"])
            self.assertEqual(set(j["argv"][2:]),set(p.modules))
            i = seq.index(anchor)
            self.assertEqual(len(seq),len(set(t["name"] for t in seq)))
            for n,t in enumerate(seq):
                self.assertEqual(t["seconds"],240)
                self.assertEqual(t["env"]["LEAN_NUM_THREADS"],"1")
                if reference:
                    self.assertNotIn(str(reference),s.encode(t["env"]).decode())
                    self.assertEqual(str(reference) in s.encode(t["argv"]).decode(),n>i)
            compared = [t["name"][5:] for t in seq[i+1:]]
            self.assertEqual(sorted(compared),sorted(set(p.owners.values())) if reference else [])
            comparisons += len(compared)
        self.assertEqual([len(cases),measurements,comparisons],[40,1390,170])
        self.assertEqual(list(root.iterdir()),[])
        expanded,_ = coverage.inventory(matrix,panel,sorted(s.ROWS))
        self.assertEqual(len(s.jobs(root,src,expanded)),480)
        src["files"]["examples/library/queue.hpp"]["sha256"]="f"*64
        with self.assertRaisesRegex(ValueError,"adapter input"):
            s.jobs(root,src,slots)


class Slots(unittest.TestCase):
    def test_serial(self):
        for promo,n in ((None,80), ("stress-prefix",180)):
            slots=sample(promo)
            ids=s.row_keys(slots)
            self.assertEqual(len(ids),n)
            if promo:
                self.assertEqual([slots[k]["arm"] for k in ids[84:88]],["lazy","lazy","eager","eager"])
            commands = [dict(keys=[k],output=k) for k in ids]
            routes = {k:dict(command=s.key(j),output=k,ordinal=0,kind="driver",wave=i+1)
                      for i,(k,j) in enumerate(zip(ids,commands))}
            s.routes(slots,commands,routes)
            routes[ids[-1]]["wave"]-=1
            with self.assertRaisesRegex(ValueError,"serial"):
                s.routes(slots,commands,routes)
            del slots[ids[-1]]
            with self.assertRaises(KeyError):
                s.row_keys(slots)

    def test_mate(self):
        slots=sample()
        a,b,c=[slots[k] for k in s.row_keys(slots)[:3]]
        s.mate(c,a)
        for bad in [b, c, dict(a,size=4),dict(a,arm=c["arm"])]:
            with self.assertRaises(ValueError):
                s.mate(c,bad)
        slots["slot/"+a["slot"]]=dict(a,controls=[])
        with self.assertRaisesRegex(ValueError,"policy"):
            s.row_keys(slots)

    def test_timeout(self):
        row=dict(startNs=5,endNs=5+s.NS_LIMIT,timeout=True,exit=-9)
        def stop(x,axis="prefix",n=16,step="proof",rss=b""):
            return s.timing(NS(axis=axis,n=n),step,x,1,x["endNs"],rss)
        self.assertIsNone(stop(row))
        for cmd in (dict(n=8),dict(axis="live"),dict(step="kernel"),dict(rss=b"123\n")):
            with self.assertRaises(ValueError):
                stop(row,**cmd)
        for bad in [dict(row,exit=0),dict(row,startNs=6),dict(row,timeout=1)]:
            with self.assertRaises(ValueError):
                stop(bad)


def fake_layout(axis, arm):
    local=s.local(axis,arm)
    support=["CompositionMode","tests.framework.KernelDeps"] if axis=="prefix" else []
    targets=[m for m in local if m not in support]
    roots={"Stress.provider" if axis=="branches" else "Stress.caller":"Proof",
           "Stress.linked":"Link","Stress.safe":"Link","Stress.wrong":"Audit","Stress.witness":"Witness"}
    if axis=="branches":
        roots["Stress.caller"]="Caller"
    return targets,support,roots


def fake_schedule(work, header, branch):
    for mod in ["Library","Program"]:
        yield "import-"+mod,["write",mod],mod+".lean"
        yield "check-"+mod,["check",mod],None
    for m in [*s.MODULES,*(["Caller"] if branch else [])]:
        yield "adapter" if m=="Caller" else m.lower(),["compile",m],m+".olean"
    yield "wrong",["reject"],None


def fake_check(code,text,ns):
    if len(code.split())!=len(text.splitlines()):
        raise ValueError("missing or unexpected audit entries: caller, provider")


def fake_replay(lines, names):
    s.same(lines,["replaying "+m for m in names],"acknowledgments")


def raw_program(mod):
    parts=[HEADER] if mod=="Library" else ["case.cpp", HEADER]
    return ("-- Declarations SHA256 "+"0"*64+"\n" +
            "".join("-- "+k+" SHA256 "+sha256(k.encode()).hexdigest()+"\n" for k in parts)).encode()


def engines(axis,src):
    def fixture(gen,*args):
        n,arm=args[-2:]
        _,_,owners=fake_layout(axis,arm)
        names=[k.split(".")[1] for k in owners]
        raw={k:k for k in [HEADER,"case.cpp","Link.lean","Witness.lean"]}
        raw.update({"Wrong.lean":"· = 24","Proof.lean":arm,"Audit.lean":" ".join(names)})
        if axis=="branches":
            raw["Caller.lean"]="x"
        return dict(arm=arm,case=f"stress-{axis}-{n:02}",answer=1,statement="goal",
                    roots=names,inputs={"Proof.lean":{"tokens":5}},nodes=[1] if arm=="lazy" else [],counts={"size":n}),raw
    def scan(lines,owners,objs):
        s.same(lines,list(objs),"scan")
        return owners, {n:dict(sha256=s.digest(path)) for n,path in objs.items()}
    def wrong(axis,text,source):
        s.need(text=="invalid","wrong")
    return NS(gen=NS(check_axioms=fake_check,M=NS(profile=lambda t:dict(self_seconds={"h":float(t)})),
                     size=lambda *a:dict(tokens=3)),fixtures=NS(fixture=fixture),
              check=NS(schedule=fake_schedule,sampled=lambda b:s.parse(b)["samples"],wrong=wrong,
                       NATIVE={(axis,n,"first"):[sha256(raw_program(m)).hexdigest()
                              for m in ("Library","Program")] for n in s.SIZES}),
              observe=NS(layout=fake_layout),framework_replay=NS(replay_outputs=fake_replay))


def observe(p,a,work,text):
    names=p.targets
    s.same(text.splitlines(),names,"object inventory")
    return dict(roots={r:dict(owner=m) for r,m in p.owners.items()},
                modules={n:dict(sha256=s.digest(work/s.module_file(n))) for n in names})


def queue_failure(axis,n):
    tails = ".tail" * (n+2) + (".tail" if axis == "live" else "")
    lhs = '23' if axis == "calls" else (
        'Applications.Bounded.getValue.write { id := "d9", root := 2, base := 1, size := 16 }.size [] 23')
    return (f"Wrong.lean:8:54: error: unsolved goals\ncase body{tails}.correct\n"
            f"V : View\nspec : Spec program V\n⊢ {lhs} = 24\n").encode()


class Synthetic(unittest.TestCase):
    """Only our reader and job wiring see bytes. No compiler, time, or historical data."""
    def setUp(self):
        def install(p):
            p.start()
            self.addCleanup(p.stop)
        install(patch.object(subprocess,"Popen",side_effect=AssertionError("no child")))
        self.files={}
        self.dirs={ROOT}
        self.now=10
        self.fault=""
        self.stop=set(s.ARMS)
        for axis in s.AXES:
            for path in s.helpers(axis,"lazy").values():
                self.files[s.ROOT/path]=b"helper"
        fs,dirs=self.files,self.dirs
        def mkdir(path, parents=False, exist_ok=False, **kw):
            if path in dirs and not exist_ok:
                raise FileExistsError(str(path))
            dirs.add(path)
        class Sink(BytesIO):
            def close(out):
                fs[out.path]=out.getvalue()
                super().close()
        def opened(path,mode):
            if mode=="rb":
                return BytesIO(fs[path])
            if mode!="xb" or path in fs:
                raise AssertionError("bad open")
            stream=Sink()
            stream.path=path
            return stream
        install(patch.multiple(Path,mkdir=mkdir,open=opened,read_bytes=lambda p:fs[p],
                   resolve=lambda p,**_:p,is_dir=lambda p:p in dirs,is_file=lambda p:p in fs,
                   stat=lambda p:NS(st_nlink=1),is_symlink=lambda p:False,
                   rglob=lambda p,pat:(f for f in fs if str(f).startswith(str(p)+"/"))))
        install(patch.object(s.os.path,"lexists",lambda p:p in fs))
        install(patch.multiple(s,review_sources=lambda _:None,pins=lambda:{"mock":"h"},
                               engines=engines,observer=observe,closure=lambda *args:{"Init":True}))
        self.slots=sample()
        self.jobs=s.jobs(ROOT,SRC,self.slots)
        self.args=(ROOT,SRC,self.slots,self.jobs,REVIEW)
        self.seals=[]

    def clock(self):
        self.now+=10
        return self.now

    def invoke(self,step,out,err):
        fs=self.files
        work=out.parent.parent/"work"
        n=step["name"]
        rss=Path(step["argv"][4])
        fs[rss]=b"100\n"
        fs[out]=fs[err]=b""
        if self.p.axis=="prefix" and self.p.n==16 and n=="proof" and self.p.arm in self.stop:
            self.now+=s.NS_LIMIT
            fs[rss]=b""
            return {"exit":-9,"timeout":True}
        for f in step["artifacts"]:
            if f.endswith(".lean"):
                fs[work/f]=raw_program(f[:-5])
            elif f.endswith(".json"):
                fs[work/f]=b'{"samples":2}'
            else:
                fs[work/f]=HEAD+f.encode()
        if n.startswith(("check-","import-")):
            m=n.split("-")[1]
            name=HEADER if m=="Library" else "case.cpp"
            fs[out]=f"Checked {name} as Stress.{m.lower()} in {m}.lean\n".encode()
        elif n in s.PROFILES:
            fs[err]=b"3.0"
        elif n=="wrong":
            fs[rss]=b"Command exited with non-zero status 1\n110\n"
            fs[out]=(b"invalid" if self.p.axis not in ("calls","live") or self.p.arm=="lazy"
                     else queue_failure(self.p.axis,self.p.n))
            return 1
        elif n=="audit":
            fs[out]="".join(f"'Stress.{r}' depends on axioms: [propext]\n" for r in self.p.recipe["roots"]).encode()
        elif n=="terms":
            fs[out]="\n".join(self.p.targets).encode()
        elif n=="kernel":
            names=self.p.modules
            fs[out]="".join("replaying "+m+"\n" for m in names).encode()
        elif n.startswith("same-"):
            fs[out]="\n".join(s.compared(self.p,n[5:])).encode()
        if n==self.fault:
            fs[out]=b"unexpected"
            return 1 if n=="proof" else 0
        return 0

    def run_index(self,i):
        slot=self.slots[self.jobs[i]["keys"][0]]
        self.p=s.prepare(slot,engines(slot["row"][7:],SRC))
        signed=s.produce(*self.args,i,self.seals[-1] if i else None,self.invoke,self.clock)
        self.seals.append(signed)

    def test_series(self):
        ids = self.projection()
        data = self.report
        states = [self.bind(k, self.by_key[k])["status"] for k in ids]
        self.assertEqual(states, ["checked"] * 76 + ["stopped"] * 4)
        self.assertFalse(data["complete"])
        self.assertEqual(len(data["proofTimeouts"]),4)
        self.assertEqual(sum(x["compared"] for x in data["pairs"]),38)
        self.assertGreater(data["proofTimeoutNs"],4*s.NS_LIMIT)
        self.assertEqual(data["chargedNs"],data["proofTimeoutNs"]+data["provedNs"])
        self.assertEqual(data["chargedNs"],sum(x["chargedNs"] for x in data["pairs"]))
        for result in data["observations"]:
            split=result["charges"]
            self.assertEqual(result["elapsedNs"],sum(split["stageNs"].values())+split["unassignedNs"])
        self.assertGreater(data["pairs"][0]["comparisonNs"],0)
        self.assertEqual(data["pairs"][-1]["comparisonNs"],0)
        self.assertTrue(all(not x["peakComplete"] and "replayed" not in x
                            for x in data["observations"][-4:]))
        with self.assertRaises(ValueError):
            s.check(*self.args,self.seals[:-1])

    def test_completed(self):
        self.stop.clear()
        ids = self.projection()
        data = self.report
        for k in ids:
            result = self.bind(k,self.by_key[k])
            self.assertEqual(result["status"],"checked")
            obs = self.by_key[k]
            self.assertEqual(result["controls"][0][1],cp.pointer(obs.result,["observed","terms","roots","Stress.wrong"]))
            item = self.slots[k]
            plan = s.PLANS[item["row"][7:]] if item["arm"]=="lazy" else "Proof"
            self.assertEqual(result["replay"][0][1],cp.pointer(obs.result,["observed","terms","modules",plan]))
        self.assertTrue(data["complete"])
        self.assertFalse(data["acceptance"])
        self.assertEqual(len(data["pairs"]),40)
        self.assertTrue(all(x["compared"] for x in data["pairs"]))
        self.assertEqual(len(set(job["env"]["TMPDIR"] for job in self.jobs)),80)
        self.assertTrue(all("Stress.expected" in r["compared"]
                            for r in data["observations"][-2:]))

    def one_sided(self,arm):
        self.stop={arm}
        for i in range(80):
            self.run_index(i)
        data=s.check(*self.args,self.seals)
        self.assertFalse(data["complete"])
        self.assertEqual(len(data["proofTimeouts"]),2)
        self.assertEqual(sum(p["compared"] for p in data["pairs"]),38)
        for r in data["observations"][-4:]:
            self.assertEqual("replayed" in r,self.slots[r["key"]]["arm"]!=arm)
            self.assertNotIn("compared",r)
            self.assertEqual(r["charges"]["stageNs"]["comparison"],0)

    def test_first_only_timeout(self):
        self.one_sided("eager")

    def test_second_only_timeout(self):
        self.one_sided("lazy")

    def projection(self):
        ids = s.row_keys(self.slots)
        for i in range(len(ids)):
            self.run_index(i)
        # The collector exits normally even when a nested proof was killed.
        stamps = {}
        for k,seal in zip(ids,self.seals,strict=True):
            stamp = dict(seal,exit=0)
            del stamp["status"]
            stamps[k] = stamp
        self.outer = dict(review=REVIEW,stamps=stamps)
        self.context = NS(outer=self.outer,slots=self.slots,approved=dict(review=REVIEW))
        self.report,self.by_key = cp.stress_readings(*self.args,self.seals,self.outer)
        self.assertEqual(list(self.by_key),ids)
        return ids

    def bind(self, k, obs):
        e = dict(owner=k,keys=[k],handler="stress",reader="b1_stress.check")
        at_checkpoint = cp.checked_owner(obs,e,self.outer["stamps"],self.slots,[],REVIEW)
        at_delivery = complete.checks(self.context,e,complete.Reading(obs,1,[]),"unused")
        self.assertEqual(at_checkpoint,at_delivery)
        return at_checkpoint[k]

    def test_censored_projection(self):
        self.stop = {"eager"}
        ids = self.projection()
        self.assertFalse(self.report["complete"])
        self.assertEqual(self.report["proofTimeouts"],ids[-4:-2])
        for k in ids:
            bound = self.bind(k,self.by_key[k])
            receipt = self.outer["stamps"][k]["sha256"]
            self.assertEqual(bound["receipt"],receipt)
            stopped = k in ids[-4:-2]
            self.assertEqual(bound["status"],"stopped" if stopped else "checked")
            if stopped:
                self.assertEqual(bound["outstanding"],dict(reason="proof-timeout",controls=self.slots[k]["controls"],
                                                           replay=self.slots[k]["replay"]))
            else:
                self.assertNotIn("outstanding",bound)
            for field in ("controls","replay"):
                self.assertEqual([r[0] for r in bound[field]],[] if stopped else self.slots[k][field])
        self.assertEqual(sum(p["compared"] for p in self.report["pairs"]),38)
        self.assertGreaterEqual(self.report["proofTimeoutNs"],2*s.NS_LIMIT)

    def test_monitor_cross_binding(self):
        k = self.projection()[-1]
        last = self.seals[-1]
        with self.assertRaisesRegex(ValueError,"supervised attempt"):
            cp.stress_readings(*self.args,[*self.seals[:-1],dict(last,exit=0)],self.outer)
        outs = self.outer["stamps"]
        for field,value in (("exit",-9),("sha256","4"*64),("command","8"*64),("startNs",0),("endNs",1)):
            other = dict(self.outer,stamps={**outs,k:dict(outs[k],**{field:value})})
            with patch.object(s,"check",return_value=self.report), self.assertRaisesRegex(ValueError,"stress (monitor|receipt)"):
                cp.stress_readings(*self.args,self.seals,other)
        with self.assertRaisesRegex(ValueError,"stress barrier review"):
            cp.stress_readings(*self.args,self.seals,dict(self.outer,review="9"*64))

    def test_no_censor_credit(self):
        ids = self.projection()
        k = ids[-1]
        o = self.by_key[k]
        ok = self.by_key[ids[0]]
        with patch.dict(ok.children[0],controls=[["proof:wrong-result",["observed","metrics","wrong"]]]), \
                self.assertRaisesRegex(ValueError,"stress disposition"):
            self.bind(ids[0],ok)
        self.assertEqual(self.bind(k,o)["status"],"stopped")
        with self.assertRaisesRegex(ValueError,"checked stress series"):
            self.bind(k,cp.Checked(o.owner,o.stamp,o.reader,o.result,o.children))
        for field,value in (("disposition","checked"),("controls",[["dummy",["observed"]]]),
                            ("replay",[["dummy",["observed"]]]),("evidence",["monitor"])):
            with patch.dict(o.children[0],{field:value}), self.assertRaisesRegex(ValueError,"stress disposition"):
                self.bind(k,o)
        with patch.dict(o.result["observed"],replayed=["Proof"]), self.assertRaisesRegex(ValueError,"later credit"):
            self.bind(k,o)
        with patch.dict(o.result["monitor"],exit=0), self.assertRaisesRegex(ValueError,"changed stress"):
            self.bind(k,o)
        with patch.dict(self.slots[k],size=8), self.assertRaisesRegex(ValueError,"stress censor scope"):
            self.bind(k,o)

    def test_recomputed(self):
        self.run_index(0)
        base=ROOT/self.jobs[0]["output"]
        path=base/"receipt.json"
        # Stronger than a seal-only test. Grant the mutation its own new digest.
        original=self.files[path]
        def mutate(fn):
            data=s.parse(original)
            fn(data)
            raw=s.encode(data)+b"\n"
            self.files[path]=raw
            seal=dict(self.seals[0],sha256=sha256(raw).hexdigest())
            with self.assertRaises(ValueError):
                s.one(*self.args,0,None,seal)
        mutate(lambda x:x["view"]["charges"]["stageNs"].update(kernel=0))
        mutate(lambda x:x["view"]["profiles"]["proof"].update(sampledHB=5))
        mutate(lambda x:x["view"]["metrics"]["proof"].update(peakKiB=123))
        mutate(lambda x:x["view"]["audit"].update(missingRejected="linked"))
        mutate(lambda x:x["recipe"].update(answer=24))
        mutate(lambda x:x["steps"][1]["step"].update(cwd="/wrong"))
        mutate(lambda x:x["steps"][1].update(startNs=x["steps"][0]["startNs"]))
        self.files[path]=original
        self.files[base/"work/Unlisted.olean"]=HEAD
        with self.assertRaisesRegex(ValueError,"extra"):
            s.one(*self.args,0,None,self.seals[0])

    def test_control(self):
        self.p=s.prepare(self.slots[self.jobs[0]["keys"][0]],engines("calls",SRC))
        original = queue_failure("calls",1).decode()
        s.wrong(self.p,None,original)
        for msg in [original.replace("23 = 24","24 = 24"),original.replace("23 = 24","23 = 25"),
                    original.replace("8:54","8:55"),queue_failure("calls",2).decode(),queue_failure("live",1).decode(),
                    original+"error: x\n",
                    "Wrong.lean:1:2: error: unsolved goals\ncase x.correct\n⊢ 23 = 124\n",
                    "Wrong.lean:1:2: error: unsolved goals\ncase x.correct\n⊢ 23 = 24\nerror: x\n"]:
            with self.assertRaisesRegex(ValueError,"wrong eager"):
                s.wrong(self.p,None,msg)

    def test_stamp_and_opponent(self):
        self.run_index(0)
        self.run_index(1)
        with self.assertRaises(FileExistsError):
            self.run_index(0)
        args=(*self.args,0,None,self.seals[0])
        path=ROOT/self.jobs[0]["output"]/"work/Proof.olean"
        self.files[path]=HEAD+b"changed"
        with self.assertRaisesRegex(ValueError,"different step"):
            s.one(*args)
        with self.assertRaisesRegex(ValueError,"changed opponent"):
            self.run_index(2)

    def test_missing_audit(self):
        self.fault="audit"
        with self.assertRaisesRegex(ValueError,"audit output"):
            self.run_index(0)
        self.assertIn(ROOT/self.jobs[0]["output"]/"failed.json",self.files)

    def test_failure(self):
        self.fault="proof"
        with self.assertRaisesRegex(ValueError,"status"):
            self.run_index(0)
        failure=s.parse(self.files[ROOT/self.jobs[0]["output"]/"failed.json"])
        self.assertEqual(failure["steps"][-1]["exit"],1)
        self.assertGreater(failure["endNs"],failure["startNs"])
        self.assertNotIn("receipt.json",[f.name for f in self.files])

    def test_wrong_judgment(self):
        for i in range(2):
            self.run_index(i)
        self.fault="same-Audit"
        with self.assertRaisesRegex(ValueError,"judgment"):
            self.run_index(2)


if __name__=="__main__":
    unittest.main()
