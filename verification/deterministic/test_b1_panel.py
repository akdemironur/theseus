"""Process-free synthetic controls with public target and slot names."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace as NS
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_panel as p


def synthetic():
    """Do not expand or execute a proposed driver."""
    slots = {}
    launch = json.loads(Path(p.BASE+"baseline-policy.json").read_text())
    panel = json.loads(Path(p.BASE+p.c.PANEL).read_text())
    rows = json.loads(Path(p.BASE+p.c.MATRIX).read_text())["rows"]
    for line in panel["schedule"]:
        name,num = line["id"].split("-")
        policy, = [r for r in rows if r["id"]==name]
        for order,arm in enumerate(line["order"]):
            for output in panel["passes"]:
                identity = dict(row=name, case="fixed", history=None, edit=None, size=None,
                                protocol="paired",trial=int(num),order=order,arm=arm,output=output)
                h = p.key(identity)
                slots["slot/"+h] = dict(identity,slot=h,lane="serial",condition=None,cohort="known",
                    policy=p.key(policy),controls=policy["controls"],replay=["panel"],input=policy["input"])
    ids = list(slots)
    jobs, reviewed, data, previous = [], {}, [], None
    for i in range(20):
        pair = ids[2*i:2*i+2]
        job = p.bind(Path("/fixture"),dict(commit="a"*40),slots,pair,launch)
        jobs.append(job)
        groups = []
        for j,k in enumerate(pair):
            reviewed[k] = dict(kind="driver",command=p.key(job),output=job["output"],wave=i+1,ordinal=j)
            code = {"B0a":7,"B0b":8,"B0":11,"B1":9}[slots[k]["arm"]]
            targets = [dict(id=a,target=b,kind=c,family=d,**{"class":e},claim=f,link=g,recipe=h,
                            wall_s=code+j,failure=None,charges=[dict(wall_s=0.01*(2*i+j+1))])
                       for a,b,c,d,e,f,g,h in panel["cases"]]
            groups.append(dict(key=k,targets=targets,**{"pass":slots[k]["output"]}))
        receipt = dict(job=job,startNs=1+i*10,endNs=10+i*10,previous=previous,steps=[],sources=job["revision"],
                       replay=dict(required="panel",perTrial=False,acknowledged=False),
                       export=dict(seal=p.key(i),endNs=2+i*10),
                       view=dict(passes=groups,host=dict(threads=1),inputs=job["revision"],failed=False))
        previous = p.stamp(receipt)["sha256"]
        data.append(receipt)
    return NS(jobs=jobs,slots=slots,reviewed=reviewed,receipts=data,panel=panel,launch=launch)


class Panel(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(subprocess,"Popen",side_effect=AssertionError("unexpected launch")))
        self.f = synthetic()

    def test_descriptor(self):
        f = self.f
        p.routes(f.slots,f.jobs,f.reviewed)
        self.assertEqual(len({j["output"] for j in f.jobs}),20)
        self.assertEqual(sum(j["revision"]==f.launch["launch"] for j in f.jobs),15)
        for j in f.jobs:
            folder = Path("/fixture")/j["output"]
            stages = list(p.steps(folder,j))
            self.assertEqual([s["name"] for s in stages],["iris","build","version","run","report"])
            self.assertEqual([s["argv"][4] for s in stages[-2:]],["run","report"])
            self.assertEqual(j["argv"][-1],str(folder/"meter"))
            self.assertEqual(j["env"]["THESEUS"],str(folder/"theseus"))
            self.assertTrue(all(s["env"]["LEAN_NUM_THREADS"]=="1" and "LEAN_PATH" not in s["env"] for s in stages))
            self.assertEqual(stages[-1]["env"],stages[-2]["env"])
            self.assertEqual(len(j["keys"]),2)

    def test_bad_route(self):
        f = self.f
        for change in [dict(kind="additional"),dict(wave=2),dict(ordinal=0),dict(command="b"*64)]:
            with self.subTest(change=change),self.assertRaises(ValueError):
                r = deepcopy(f.reviewed)
                r[f.jobs[0]["keys"][1]].update(change)
                p.routes(f.slots,f.jobs,r)
        slots = deepcopy(f.slots)
        slots[f.jobs[0]["keys"][0]]["arm"]="B1"
        with self.assertRaises(ValueError): p.row_keys(slots)
        jobs = deepcopy(f.jobs)
        jobs[0]["env"]["LEAN_NUM_THREADS"]="2"
        with self.assertRaises(ValueError): p.routes(f.slots,jobs,f.reviewed)

    def recount(self):
        f = self.f
        # Re-sign all links so rejection cannot merely be a stale outer digest.
        prev = None
        for r in f.receipts:
            r["previous"] = prev
            prev = p.stamp(r)["sha256"]
        return p.summarize(f.slots,f.jobs,f.receipts,f.panel)

    def test_noise(self):
        report = self.recount()
        self.assertEqual((len(report["costs"]),len(report["pairs"])),(20,20))
        self.assertEqual(len(report["failedOwners"]),0)
        self.assertFalse(report["acceptance"])
        self.assertIsNone(report["impactVerdict"])
        for e in report["contrasts"]:
            if e["scope"]=="all":
                self.assertEqual(e["b0aMinusB0b"],[-27]*5)
                self.assertEqual(e["b0MinusB1"],[54]*5)
                self.assertEqual([e["medianAbsoluteNoise"],e["medianImpact"]],[27,54])

    def test_censor(self):
        r = self.f.receipts[-1]
        r["view"]["failed"] = True
        r["view"]["passes"][0]["targets"][0]["failure"]="audit"
        out = self.recount()
        self.assertEqual(out["failedOwners"],[r["job"]["keys"][0]])
        item, = [e for e in out["contrasts"] if e["scope"]=="all" and e["output"]=="fresh"]
        self.assertIsNone(item["medianImpact"])
        self.assertIsNone(item["b0MinusB1"][-1])
        self.assertEqual(len(out["costs"]),20)

    def test_bad_target_or_arm(self):
        f = self.f
        base = deepcopy(f.receipts[-1])
        for change in ("role","class","claim","recipe","missing","duplicate","scope","overlap",
                       "implementation","support","host","costs","export","wrong-pass"):
            r = f.receipts[-1] = deepcopy(base)
            peer = f.receipts[-2]
            batch = r["view"]["passes"]
            group = batch[-1]["targets"]
            if change=="role": group[0]["kind"]="client"
            elif change in ("class","claim","recipe"): group[0][change]="changed"
            elif change=="missing": group.pop()
            elif change=="duplicate": group[1]=group[0]
            elif change=="scope": r["replay"]["perTrial"]=True
            elif change=="overlap": r["startNs"]=peer["endNs"]-1
            elif change=="implementation": r["sources"]="altered identical statement"
            elif change=="support": r["view"]["inputs"]="hidden private proof"
            elif change=="host": r["view"]["host"]["threads"]=4
            elif change=="costs": batch[-1]["targets"]=batch[0]["targets"]
            elif change=="export": r["export"]["seal"]=peer["export"]["seal"]
            elif change=="wrong-pass": batch.reverse()
            with self.subTest(change=change),self.assertRaises(ValueError): self.recount()

    def test_profile(self):
        trace = dict(threads=[dict(stackTable=dict(frame=[0,1,2],prefix=[None,0,1]),
                     frameTable=dict(func=[0,1,2]),funcTable=dict(name=[0,1,2]),
                     stringArray=["root","Elab.async x","Elab.definition.value y"],
                     samples=dict(stack=[0,1,2],weight=[100,1e6,2e6]))])
        self.assertEqual(p.sampled(trace),3)
        trace["threads"][0]["samples"]["weight"][1]=-1
        with self.assertRaises(ValueError): p.sampled(trace)

    def test_pass_streams(self):
        # A generated miniature reader output. No launch archive or real meter is loaded.
        root = Path(self.enterContext(TemporaryDirectory()))
        dest = root/"meter"
        dest.mkdir()
        job = self.f.jobs[0]
        machine = dict(cli=job["env"]["THESEUS"],cli_sha256="0"*64,threads=1,stage_timeout_s=240,
            tools={"lake":"example","lean":"example","clang++-22":"example"},
            platform="host",cpu="cpu",cpus=4,python="3",memory_bytes=600,pins="pin")
        p.save(dest/"machine.json",machine)
        recipe = [("audit",["lean","-j1","Trial.lean"],"Trial.olean")]
        panel,inv,plan,tasks,out = dict(cases=[]),dict(signatures={}),dict(cases=[]),{},dict(rows=[])
        for index in range(27):
            name = f"test{index}"
            tasks[name] = dict(adapters=[],controls=["checked"])
            inv["signatures"][name]="signature"
            attempt = dict(claim="root",rules=["checked"],hints=[])
            plan["cases"].append(dict(id=name,link="link",attempts=[attempt]))
            panel["cases"].append([name,name,"body","family","interactive","root","link",p.key(recipe)])
            for label in p.PASSES:
                folder = dest/f"{index:03d}-0-{label}"
                folder.mkdir()
                (folder/"Trial.lean").write_text("synthetic")
                (folder/"audit.rss").write_text("789\n")
                p.save(folder/"stages.json",[dict(stage="audit",command=recipe[0][1],returncode=0,
                    timeout=False,wall_s=.001,log="mock",peak_kib=789,bytes=5,artifact="mock")])
                out["rows"].append(dict(id=name,target=name,attempt=0,eligible=True,claim="root",
                    failure=None,kind="body",family="family",wall_s=.001,adapter=None,
                    **{"pass":label,"class":"interactive"}))
        p.save(dest/"inputs.json",dict(plan=plan))
        meter = NS(measure=lambda plan,inv,dest,run: out if run is False else self.fail("launch"),
                   comparison=lambda inv:tasks,commands=lambda case,a:recipe)
        result = (json.dumps(out,sort_keys=True,indent=2)+"\n").encode()
        (dest/"summary.json").write_bytes(result)
        for name in ("run","report"):
            (root/(name+".out")).write_bytes(result)
            (root/(name+".err")).write_bytes(b"")
        steps = [dict(measured=dict(exit=0),startNs=1,endNs=2_000_000_000)]*2
        def check():
            return p.meter_view(root,job,meter,plan,inv,panel,steps)
        view = check()
        self.assertEqual([len(g["targets"]) for g in view["passes"]],[27,27])
        self.assertFalse(view["failed"])
        (root/"report.out").write_bytes(result+b" ")
        with self.assertRaisesRegex(ValueError,"streams"): check()
        (root/"report.out").write_bytes(result)
        (dest/"003-0-fresh/audit.rss").write_text("999\n")
        with self.assertRaisesRegex(ValueError,"RSS"): check()

    def test_raw(self):
        path = Path(self.enterContext(TemporaryDirectory()))
        step = dict(name="build")
        metrics = dict(cpuUs=5,peakKiB=10,exit=0,loadStart=[0]*3,loadEnd=[1]*3)
        for suffix in ("out","err"): (path/("build."+suffix)).write_bytes(b"")
        p.raw(path,step,1,2,metrics)
        for changes in [dict(peakKiB=-10),dict(cpuUs=True),dict(loadEnd=[None]*3)]:
            with self.assertRaises(ValueError): p.raw(path,step,1,2,dict(metrics,**changes))
        rss = path/"audit.rss"
        rss.write_text("789\n")
        row = dict(stage="audit",command=["lean","-j1"],returncode=0,timeout=False,wall_s=2.0,
                   log="synthetic",peak_kib=789,bytes=100,artifact="synthetic")
        recipe = ("audit",row["command"],"Trial.olean")
        p.stage_view(path,recipe,row)
        for changes in [dict(command=["lean","-j2"]),dict(wall_s=True),dict(peak_kib=999),
                        dict(timeout=True),dict(timeout=True,returncode=-9),dict(fabricated=100)]:
            with self.assertRaises(ValueError): p.stage_view(path,recipe,dict(row,**changes))
        rss.write_text("")
        with self.assertRaises(ValueError): p.stage_view(path,recipe,row)


if __name__ == "__main__":
    unittest.main()
