"""Public text projections, invented metadata and receipts only."""
from copy import deepcopy
import json
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch


def forbid(event, args):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(forbid)
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(Path.cwd()/"verification/deterministic")]
import b1_loopcuts as b
import b1_plan as q
import b1_physical as l

FAKE = dict(roots=["/fake/lib"],tools={k:dict(path="/fake/bin/"+k)
            for k in "lean checker lake clang importer".split()})
RUNNERS = {l.runner:9,q.runner:8}


def logs(r,s,texts):
    lines = [f"'{k}' depends on axioms: [propext]" for k in r.roots(s)]
    lines += [f"paired {a} {z}" for a,z in r.equal(s)]
    lines += [f"root {k} expanded=42 distinct=11" for k in r.roots(s)]
    lines += ["matched "+r.target(s)]
    lines += [f"projected {m} declarations=14 imports=2 bodies=3 occurrences=77" for m in list(texts)[:-1]]
    lines += ["checked "+" ".join(s[k] for k in ("row","case","arm"))]
    result = {r.AUDIT:"\n".join(lines)}
    if r is q.runner:
        result[q.REVIEW] = "" if q.eager(s) else "\n".join(
            json.dumps(q.outline(n),sort_keys=True,separators=(",",":")) for n in q.NAMES[s["case"]])
    return result


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix = json.loads((b.ROOT/b.p.BASE/"matrix/plan.json").read_text())
        cls.slots = {r:r.base_slots(cls.matrix) for r in RUNNERS}
        cls.data = {}
        for r,slots in cls.slots.items():
            deps = r.support()
            for k,s in slots.items():
                folder = HERE/(r.ROW+"-"+s["slot"])
                cls.data[k] = r.recipe(folder,s,deps)

    def jobs(self,r,slots,routes=None):
        return r.proposals(HERE,dict(commit="1"*40),slots,routes,self.matrix,FAKE)

    def test_slots(self):
        found = set()
        for r,n in RUNNERS.items():
            slots = self.slots[r]
            self.assertEqual(len(slots),n)
            jobs,missing = self.jobs(r,slots)
            self.assertEqual(missing,{})
            self.assertEqual(list(slots),list(jobs))
            routes = {k:dict(ordinal=0,wave=i,output=j["output"],command=b.key(j))
                      for i,(k,j) in enumerate(jobs.items(),1)}
            self.assertEqual(self.jobs(r,slots,routes)[0],jobs)
            for k,j in jobs.items():
                s = slots[k]
                self.assertEqual(j["keys"],[k])
                self.assertEqual(j["lane"],"serial")
                self.assertEqual(s["replay"],list(r.endpoints(s)))
                self.assertEqual(s["controls"],list(r.controls(s)))
                found.add(j["output"])
            a,z = list(slots)[:2]
            for name in ("ordinal","wave","output","command"):
                bad = deepcopy(routes)
                bad[z][name] = 1 if name=="ordinal" else bad[a][name]
                with self.assertRaises(ValueError):
                    self.jobs(r,slots,bad)
            for name in ("cohort","arm","case","trial","input","policy","replay","controls"):
                bad = deepcopy(slots)
                bad[z][name] = []
                with self.assertRaises(ValueError):
                    self.jobs(r,bad)
            with self.assertRaises(ValueError):
                self.jobs(r,dict(reversed(list(slots.items()))))
            with patch.dict(r.PINS,{next(iter(r.PINS)):"0"*64}),self.assertRaises(ValueError):
                r.support()
            other=dict(slots,promoted=dict(slots[a],protocol="paired"))
            self.assertIn("promoted",self.jobs(r,other)[1])
        self.assertEqual(len(found),17)

    def test_scope(self):
        for r,slots in self.slots.items():
            for k,s in slots.items():
                text,case,files = self.data[k]
                modules = [m for m in case["order"] if m in text]
                self.assertEqual(modules,list(text))
                self.assertEqual(modules[-1],r.AUDIT)
                self.assertTrue(set(r.templates(s))|{r.SELF,b.SELF,b.t.SELF,b.p.SELF} <= set(files))
                self.assertNotRegex("\n".join(text.values()),r"\b(sorry|admit|native_decide|unsafe)\b")
                self.assertEqual(re.findall(r"^#print axioms (\S+)",text[r.AUDIT],re.M),r.roots(s))
                self.assertEqual(text[r.AUDIT].count("  checkPass env"),len(r.edges(s)))
                self.assertEqual(text[r.AUDIT].count("  unless Kernel.isDefEqGuarded"),len(r.equal(s)))
                visible = b.p.links.restrict(r.MEASURED,case["graph"],{})
                self.assertNotIn(r.AUDIT,visible["graph"])
                bad=deepcopy(visible)
                bad["graph"][r.AUDIT]=case["graph"][r.AUDIT]
                with self.assertRaises(ValueError):
                    r.scope(s,case,text,bad)

    def test_arms(self):
        for k,s in self.slots[l.runner].items():
            text,case,_=self.data[k]
            self.assertIn("theorem wrongSite",text[l.CTRL])
            self.assertIn("theorem unpaidStop",text[l.CTRL])
            self.assertIn("theorem stalledRejected",text[l.CTRL])
            self.assertNotIn("theorem drainUntil",text.get("LoopPartial",""))
            self.assertNotIn("theorem traversal ",text[l.BASE])
            self.assertNotIn("theorem clear ",text[l.BASE])
            self.assertNotIn("theorem invoke ",text[l.BASE])
            self.assertEqual("Plan.run site.pos" in text[l.INPUT],l.manual(s))
            self.assertEqual("theorem inferred" in text[l.INPUT],l.inferred(s))
            self.assertEqual("exact combine " in text[l.INPUT],s["arm"]=="constructor")
            self.assertIn(l.subject(s),text[l.REVIEW])
            self.assertIn("tests/framework/partial/list.hpp",b.origins(case,text))
            if s["case"]=="partial":
                self.assertIn("theorem payments",text["LoopFixture"])
                self.assertIn("have call := canonical",text["LoopFixture"])
            else:
                self.assertIn("canonical projectedLink",text[l.REVIEW])
            if s["case"]=="drain":
                self.assertIn("theorem inEitherPhase",text[l.REVIEW])
                self.assertIn("phase = .live ∨ phase = .destroying",text[l.REVIEW])

    def test_outlines(self):
        self.assertEqual([[len(q.outline(n)) for n in items] for items in q.NAMES.values()],
                         [[3,3,2],[3],[5],[4,6]])
        self.assertTrue(q.outline("pointeeStore")[-1]["manual"])
        for bad in ("  | [] 1 =>\n","  | [] 0 =>\n  | [] 0 =>\n",
                    "  | [] 1 =>\n  | [1] by_hand\n","  | [] 2 =>\n  | [1] 0 =>\n  | [0] 0 =>\n"):
            with patch.object(q,"instructions",return_value=bad),self.assertRaises(ValueError):
                q.outline("invoke")
        for k,s in self.slots[q.runner].items():
            text,_,_=self.data[k]
            self.assertIn("check_recipe_rollback",text[q.REVIEW])
            self.assertNotIn("check_recipe_rollback",text[q.INPUT])
            self.assertEqual("cpp_reconstruct" in text[q.INPUT],not q.eager(s))
            if not q.eager(s):
                self.assertNotIn("theorem direct :",text["RecipeFacts"])
                for n in q.NAMES[s["case"]]:
                    self.assertIn(q.instructions(n), text[q.INPUT])
                    self.assertIn(q.instructions(n), text[q.REVIEW])

    def test_observations(self):
        for r,slots in self.slots.items():
            for k,s in slots.items():
                text,case,_=self.data[k]
                data=logs(r,s,text)
                z=r.reports(case,s,text,data)
                self.assertIn(r.MEASURED,z["positive"])
                self.assertIn(r.AUDIT,z["downstream"])
                raw=data[r.AUDIT]
                for line in raw.splitlines():
                    with self.assertRaises(ValueError):
                        r.reports(case,s,text,dict(data,**{r.AUDIT:raw.replace(line+"\n","") if not raw.endswith(line)
                                                          else raw.removesuffix(line)}))
                for key,value in ((r.MEASURED,"warning"),(r.AUDIT,raw+"\nextra"),
                                  (r.AUDIT,raw.replace("42 distinct","2 distinct")),
                                  (r.AUDIT,raw.replace("propext","sorryAx"))):
                    with self.assertRaises(ValueError):
                        r.reports(case,s,text,dict(data,**{key:value}))
                if r is q.runner and not q.eager(s):
                    with self.assertRaises(ValueError):
                        r.reports(case,s,text,dict(data,**{q.REVIEW:data[q.REVIEW].replace('"path":[]','"path":[0]')}))

    def test_charges(self):
        for r,slots in self.slots.items():
            jobs,_=self.jobs(r,slots)
            for k,s in slots.items():
                job=jobs[k]
                text,case,files=self.data[k]
                raw=dict(wholeFiles={f:3 for f in files},generated={m:b.p.n.lex(v,".lean") for m,v in text.items()},
                         generatedBytes={m:44 for m in text},translated={})
                bill=r.prices(case,s,text,raw)
                self.assertEqual(bill["allTokens"],sum(bill["tokens"].values()))
                self.assertEqual(list(bill["matrixViews"]),r.CHARGES)
                self.assertEqual(bill["throughInput"][-1],r.MEASURED)
                raw["generated"][r.MEASURED]-=1
                with self.assertRaises(ValueError):
                    r.prices(case,s,text,raw)
                steps=list(r.steps(HERE/job["output"],dict(case=case,system=FAKE,limits=r.LIMITS)))
                anchor,=[e for e in steps if e["name"]=="compile-"+r.MEASURED]
                self.assertEqual((job["argv"],job["env"]),(anchor["argv"],anchor["env"]))
                stamps=[(step["name"],dict(startNs=i*3,endNs=i*3+1,userUs=3,systemUs=1,peakKiB=123))
                        for i,step in enumerate(steps)]
                self.assertEqual(list(r.summarize(case,stamps,0,len(stamps)*3)["builds"]),case["order"])


if __name__=="__main__":
    unittest.main()
