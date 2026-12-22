"""Static registration, projection, evidence and cost controls. No child processes."""
from copy import deepcopy
import json
from pathlib import Path
import re
import sys
import unittest

def deny(event,_):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)

sys.addaudithook(deny)
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_record_change as x
from b1_record_change import assign as a, b, r

SYSTEM=dict(roots=["/synthetic/lib"],tools={n:dict(path="/synthetic/bin/"+n)
            for n in ("lean","checker","importer","lake","clang")})


class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix=json.loads((b.ROOT/b.BASE/"matrix/plan.json").read_text())
        cls.slots=a.base_slots(cls.matrix)
        support=a.support()
        cls.cases=[(s,*a.recipe(HERE,s,support)) for s in cls.slots.values()]

    def test_ordered(self):
        def plan(slots,routes=None):
            return a.proposals(HERE,dict(commit="c"*40),slots,routes,self.matrix,SYSTEM)
        jobs,missing=plan(self.slots)
        self.assertFalse(missing)
        self.assertEqual(len(set(j["output"] for j in jobs.values())),2)
        routes={k:dict(command=b.key(j),ordinal=0,output=j["output"],wave=i)
                for i,(k,j) in enumerate(jobs.items(),1)}
        self.assertEqual(plan(self.slots,routes)[0],jobs)
        u,v=jobs
        for field in ("wave","command","output","ordinal"):
            bad=deepcopy(routes)
            bad[v][field]=1 if field=="ordinal" else routes[u][field]
            with self.assertRaises(ValueError):
                plan(self.slots,bad)
        for items in ([(u,self.slots[u])],list(reversed(self.slots.items()))):
            with self.assertRaises(ValueError):
                plan(dict(items))
        for field in ("case","replay","controls","order","protocol","arm"):
            bad=deepcopy(self.slots)
            bad[u][field]=None
            with self.assertRaises(ValueError):
                plan(bad)

    def test_identity(self):
        signatures=[]
        for s,texts,case,files in self.cases:
            shared=s["arm"]=="shared"
            self.assertEqual(list(texts),[r.PRE,r.SOURCE,r.MEASURE,x.COPY_SOURCE,r.PEER,r.NEG,r.AUDIT])
            self.assertEqual([m for m in case["order"] if m in texts],list(texts))
            self.assertIn("Rejection",case["graph"])
            self.assertEqual(r.D in case["graph"],shared)
            self.assertIn("OtherRole.sourceB",texts[x.COPY_SOURCE])
            self.assertNotIn("import RoleSource",texts[r.PEER])
            self.assertNotIn("import RoleMeasured",texts[r.NEG])
            self.assertIn("import RoleInputs",texts[r.NEG])
            self.assertIn("Pair.Rejection.leaky",texts[r.NEG])
            self.assertEqual(texts[r.AUDIT].count("  crossed "),2)
            self.assertEqual(texts[r.AUDIT].count("different proof copies"),1)
            for name in a.endpoints(s).values():
                self.assertIn("#print axioms "+name,texts[r.SOURCE]+texts[r.MEASURE])
            self.assertIn(x.u.RecordReuse.SELF,files)
            self.assertTrue(x.EXTRA_PINS.keys()<=set(files))
            signatures.append([re.sub(r"\s+"," ",t.split("theorem "+n+" ",1)[1].split(":=",1)[0].strip())
                for t,n in ((texts[r.MEASURE],"dispatch"),(texts[r.NEG],"rejectReplay"))])
        self.assertEqual(*signatures)

    def test_controls(self):
        for s,texts,case,_ in self.cases:
            args=s["case"],s["arm"]
            checks,types,_=a.evidence(*args)
            log={m:"" for m in case["order"]}
            for m,src in texts.items():
                log[m]="".join(f"'{n}' depends on axioms: [propext]\n"
                        for n in re.findall(r"^#print axioms (\S+)$",src,re.M))
            suffix="\n".join(r.l.expectations(*args,checks,types))+"\n"
            log[r.AUDIT]="rejected crossed binding arguments in both directions\n"+suffix
            self.assertTrue(a.reports(case,s,texts,log)["review"])
            for name,value in [(r.AUDIT,suffix),(r.AUDIT,log[r.AUDIT]+suffix),
                               (r.NEG,log[r.NEG].replace("propext","unknown")),
                               (r.NEG,""),(r.MEASURE,""),(x.COPY_SOURCE,"")]:
                with self.assertRaises(ValueError):
                    a.reports(case,s,texts,{**log,name:value})

    def test_accounting(self):
        for s,texts,case,files in self.cases:
            steps=list(a.steps(HERE,dict(case=case,system=SYSTEM,limits=a.LIMITS)))
            self.assertEqual(steps[-3]["argv"][2:],case["order"])
            self.assertEqual([step["name"] for step in steps if step["cwd"]!=str(b.ROOT)],
                             ["write-EditA","read-EditA","write-EditB","read-EditB"])
            raw=dict(wholeFiles={f:1 for f in files if Path(f).suffix in (".lean",".cpp",".hpp",".py")},
                     translated={m:2 for m in case["native"]},generatedBytes={m:3 for m in texts},
                     generated={m:b.n.lex(x,".lean") for m,x in texts.items()})
            bill=a.prices(case,s,texts,raw)
            self.assertEqual(sum(bill["tokens"].values()),bill["allTokens"])
            self.assertEqual(len(bill["byStage"]["changedInputs"]),2)
            self.assertEqual(bill["bindingProducer"]["stage"],"measured-support")
            self.assertEqual(sum(bill["withinApplication"].values()),raw["generated"][r.MEASURE])
            self.assertIn(r.PEER+".lean",bill["byStage"]["projectedReview"])
            raw["generated"][r.MEASURE]+=1
            with self.assertRaises(ValueError):
                a.prices(case,s,texts,raw)


if __name__=="__main__":
    unittest.main()
