"""Synthetic receipts and public template checks. Never start a process."""
from pathlib import Path
import copy
import json
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
def forbid(event,args):
    if event in ("subprocess.Popen","os.fork","os.system","os.exec","os.posix_spawn","socket.connect"):
        raise AssertionError(event)
if __name__=="__main__":
    sys.addaudithook(forbid)
sys.path[:0]=[str(HERE),"verification/deterministic"]
import b1_controls as c
t,a=c.t,c.assign
FAKE=dict(roots=["/synthetic/lib"],tools={k:dict(path="/synthetic/bin/"+k)
             for k in ("lean","checker","importer","lake","clang")})
MATRIX=json.loads(Path(c.BASE+"matrix/plan.json").read_bytes())
SRC=dict(commit="a"*40)


class PublicControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.slots=a.base_slots(MATRIX)
        cls.jobs,_=a.proposals(HERE,SRC,cls.slots,None,MATRIX,FAKE)
        cls.cases={s["case"]:a.recipe(HERE/cls.jobs[k]["output"],s,None) for k,s in cls.slots.items()}

    def test_roster(self):
        self.assertEqual(len(self.slots),6)
        self.assertEqual(list(self.cases),["refs","search","next-code","offset","owner-gate","list-gate"])
        self.assertEqual(len(set(c.key(job) for job in self.jobs.values())),6)
        self.assertTrue(c.SOURCE_PINS.keys()<=set(a.sources(list(self.slots.values()))))
        for k,s in self.slots.items():
            job=self.jobs[k]
            self.assertEqual(job["lane"],"independent")
            self.assertEqual(job["keys"],[k])
            self.assertEqual(job["policy"],c.key([dict(policy=c.key(s),lane="independent",revision=SRC["commit"])]))
        for field,v in [("arm","other"),("lane","serial"),("protocol","compare"),("controls",[])]:
            slots=copy.deepcopy(self.slots)
            slots[next(iter(slots))][field]=v
            with self.assertRaises(ValueError):
                a.proposals(HERE,SRC,slots,None,MATRIX,FAKE)
        matrix=copy.deepcopy(MATRIX)
        next(row for row in matrix["rows"] if row["id"]=="controls")["due"]=4
        with self.assertRaises(ValueError):
            a.base_slots(matrix)

    def test_order(self):
        routes={k:dict(command=c.key(j),output=j["output"],wave=3,ordinal=0) for k,j in self.jobs.items()}
        routes["checkpoint-2"]=dict(wave=4)
        self.assertEqual(a.proposals(HERE,SRC,self.slots,routes,MATRIX,FAKE),(self.jobs,{}))
        for field,value in [("command","0"*64),("output","other"),("ordinal",1),("wave",4)]:
            changed=copy.deepcopy(routes)
            changed[next(iter(self.slots))][field]=value
            with self.assertRaises(ValueError):
                a.proposals(HERE,SRC,self.slots,changed,MATRIX,FAKE)

    def test_steps(self):
        for k,s in self.slots.items():
            site=s["case"]
            texts,case,files=self.cases[site]
            self.assertEqual(case["root"],t.AUDIT)
            self.assertEqual(case["order"][-1],t.AUDIT)
            job=self.jobs[k]
            folder=HERE/job["output"]
            steps=list(a.steps(folder,dict(case=case,system=FAKE,limits=a.LIMITS)))
            names=[x["name"] for x in steps]
            self.assertEqual(len(set(names)),len(names))
            self.assertEqual(names[-3:],["replay","fresh","fresh-input"])
            self.assertEqual([v[8:] for v in names if v.startswith("compile-")],case["order"])
            anchor=steps[names.index("compile-"+t.INPUT)]
            self.assertEqual((anchor["argv"],anchor["env"]),(job["argv"],job["env"]))
            current=set(case["native"])
            changed={r[0] for r in c.MUTATIONS.get(site,[])}
            self.assertEqual(current,{w[6:] for w in names if w.startswith("write-")})
            self.assertEqual(current,{w[5:] for w in names if w.startswith("read-")})
            for m in current:
                i=names.index("write-"+m)
                self.assertEqual(steps[i]["argv"],steps[i+1]["argv"]+["--write"])
                self.assertEqual(names[i+1],"read-"+m)
            expected={prefix+m for prefix in ("read-","write-") for m in changed}
            for step in steps:
                self.assertEqual(step["cwd"],str(folder/c.EXTRA if step["name"] in expected else c.ROOT))
            self.assertTrue(set(files).isdisjoint(c.cpp(site)[2]))
            self.assertIn(c.TERMS,files)
            self.assertIn(a.SELF,files)

    def test_proof_separation(self):
        for site,(texts,case,files) in self.cases.items():
            for mod in (t.INPUT,t.TEST):
                altered=copy.deepcopy(case)
                if mod==t.INPUT:
                    altered["graph"][mod]["imports"].append(t.TEST)
                elif site in c.MUTATIONS:
                    altered["graph"][mod]["imports"].append(t.LINK)
                elif site in t.GATES:
                    altered["graph"]["ControlWitness"]["imports"].append(t.INPUT)
                else:
                    altered["graph"][t.AP+"AdvanceCode"]["imports"].append(t.AP+"AdjustCode")
                with self.assertRaises(ValueError):
                    c.scope(site,altered)
            for names,blocked,required in t.checks(site):
                self.assertTrue(required)
                for n in names+required:
                    self.assertIn(chr(96)*2+n,texts[t.AUDIT])
            for mod in c.cpp(site)[1]:
                self.assertIn("example : Preserved."+mod+" = ",texts[t.AUDIT])

    def test_deltas(self):
        for site in ("refs","search"):
            _,_,payload=c.cpp(site)
            for mod,_,path,old,new in c.MUTATIONS[site]:
                for rel in c.PRIMARY[site]:
                    current=c.source(c.LIB+rel)
                    self.assertEqual(payload[mod+"/"+c.LIB+rel],
                                     current.replace(old,new) if rel==path else current)
            with tempfile.TemporaryDirectory(dir=HERE if HERE.is_relative_to(Path("/tmp")) else None) as td:
                folder=Path(td)
                with self.assertRaises(ValueError):
                    c.overlay(folder,site)
                hashes=c.overlay(folder,site,True)
                self.assertEqual(hashes,{k:c.cov.digest(v.encode()) for k,v in payload.items()})
                self.assertEqual(c.overlay(folder,site),hashes)
                path=folder/c.EXTRA/"extra"
                path.write_text("drift")
                with self.assertRaises(ValueError):
                    c.overlay(folder,site)
                path.unlink()
                (folder/c.EXTRA/next(iter(payload))).write_text("stale")
                with self.assertRaises(ValueError):
                    c.overlay(folder,site)
        path=c.LIB+"ref_array.hpp"
        with patch.dict(c.SOURCE_PINS,{path:"f"*64}):
            with self.assertRaises(ValueError):
                c.cpp("refs")

    def test_reports(self):
        for s in self.slots.values():
            site=s["case"]
            texts,case,files=self.cases[site]
            names=t.law(site)+t.operation(site)+[v for group in t.controls(site).values() for v in group]
            logs=dict.fromkeys(case["order"],"")
            lines=["checked preservation "+site]+["'"+n+"' depends on axioms: [propext]" for n in names]
            self.assertEqual(texts[t.AUDIT].split("#print axioms ")[1:],[n+"\n" for n in names])
            logs[t.AUDIT]="\n".join(lines)
            obs=a.reports(case,s,texts,logs)
            self.assertEqual([p[0] for p in obs["roles"]],names)
            for tamper in (lines[1:],lines[:-1],lines+[lines[-1]],lines[:-1]+[lines[-1].replace("propext","fake")]):
                with self.assertRaises(ValueError):
                    a.reports(case,s,texts,{**logs,t.AUDIT:"\n".join(tamper)})
            with self.assertRaises(ValueError):
                a.reports(case,s,texts,{**logs,t.INPUT:"unexpected"})

    def test_prices(self):
        for s in self.slots.values():
            site=s["case"]
            texts,case,files=self.cases[site]
            raw=dict(wholeFiles=dict.fromkeys([*files,*c.cpp(site)[2]],1),
                     generated={m:c.n.lex(t0,".lean") for m,t0 in texts.items()},
                     translated=dict.fromkeys(case["native"],1),generatedBytes={})
            bill=a.prices(case,s,texts,raw)
            self.assertEqual(bill["allTokens"],sum(sum(cost.values()) for cost in raw.values()))
            self.assertTrue(c.cpp(site)[2].keys()<=bill["byStage"]["nativeSource"].keys())
            raw["generated"][t.INPUT]+=1
            with self.assertRaises(ValueError):
                a.prices(case,s,texts,raw)

    def test_mutation_receipt(self):
        # Exercise only the extra receipt reader. The kernel graph and tool verification
        # are tested independently by the common runner and are replaced with a mock.
        with tempfile.TemporaryDirectory(dir=HERE if HERE.is_relative_to(Path("/tmp")) else None) as tmp:
            k=next(iter(self.slots))
            s,job=self.slots[k],self.jobs[k]
            site=s["case"]
            self.assertEqual(site,"refs")
            folder=Path(tmp)
            texts,case,files=a.recipe(folder,s,None)
            names=t.law(site)+t.operation(site)+[v for group in t.controls(site).values() for v in group]
            audit="checked preservation "+site+"\n"+"".join("'"+n+"' depends on axioms: [propext]\n" for n in names)
            ctx=dict(case=case,files=dict.fromkeys(files,"a"*64),system=FAKE,limits=a.LIMITS,
                     generated={m:c.cov.digest(v.encode()) for m,v in texts.items()})
            stages=list(a.steps(folder,ctx))
            anchor=next(step for step in stages if step["name"]=="compile-"+t.INPUT)
            job=dict(job,argv=anchor["argv"],env=anchor["env"])
            events=[]
            (folder/"trial").mkdir()
            delta=c.overlay(folder,site,True)
            for name,src in texts.items():
                (folder/(name+".lean")).write_text(src)
            for j,step in enumerate(stages):
                name=step["name"]
                event=dict(startNs=2*j+2,endNs=2*j+3,exit=0,userUs=1,systemUs=2,peakKiB=4)
                events.append(event)
                after=None
                if step["output"]:
                    path=Path(step["output"])
                    path.parent.mkdir(exist_ok=True,parents=True)
                    path.write_text("synthetic")
                    after=c.digest(path)
                log=c.b.stage_file(folder,name,"log")
                log.write_text({"compile-"+t.AUDIT:audit,"fresh-input":"replaying ControlInput with --fresh"}.get(name,""))
                row=c.b.stage_row(step,log,event,2*j+1,2*j+4,after)
                c.b.stage_file(folder,name,"json").write_text(json.dumps(row))
            def pretend(trial,graph,context):
                self.assertEqual(context["files"],dict(ctx["files"],**delta))
                return dict(checked=graph["order"],fresh=True)
            def bill(*args):
                return dict(wholeFiles=dict.fromkeys(files,1),
                            generated={m:c.n.lex(t0,".lean") for m,t0 in texts.items()},
                            translated=dict.fromkeys(case["native"],1),generatedBytes={})
            def inspect():
                return a.record(folder,ctx,texts,s,job,"0"*64,1,2*len(events)+2,events)
            with patch.object(c.replay,"verify",side_effect=pretend),patch.object(c.n,"costs",side_effect=bill):
                receipt=inspect()
                self.assertEqual(receipt["overlays"],delta)
                self.assertEqual(receipt["stageContexts"]["write-ChangedIndex"],str(folder/c.EXTRA))
                self.assertEqual(receipt["elapsed"]["stages"]["translation"]["commands"],2*len(case["native"]))
                self.assertTrue(delta.keys()<=receipt["prices"]["byStage"]["nativeSource"].keys())
                events[2]["startNs"]=events[1]["startNs"]
                with self.assertRaises(ValueError):
                    inspect()
                events[2]["startNs"]=6
                c.b.stage_file(folder,"read-ChangedIndex","log").write_text("untrusted")
                with self.assertRaises(ValueError):
                    inspect()

    def test_companion_checklist(self):
        roots=c.checkpoint_requirements(MATRIX)
        self.assertEqual(list(roots),["checkpoint-"+str(i) for i in (2,4,7,11)])
        self.assertEqual(len(set(roots["checkpoint-2"])),36)
        c.require_companions(MATRIX,roots)
        with self.assertRaises(ValueError):
            c.require_companions(MATRIX,dict(reversed(list(roots.items()))))
        roots["checkpoint-4"].pop()
        with self.assertRaises(ValueError):
            c.require_companions(MATRIX,roots)


if __name__=="__main__":
    unittest.main()
