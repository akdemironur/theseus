"""Static recipe and in-memory reader tests, with child processes prohibited."""
from copy import deepcopy
from pathlib import Path
import json
import re
import sys
import unittest
from unittest.mock import patch


def forbid(event, _):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(forbid)
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_specialize as a
import b1_projection as p

FAKE = dict(roots=["/fake/lib"],tools={tool:dict(path="/fake/bin/"+tool)
            for tool in "lean checker lake clang importer".split()})
R = a.runner


def synthetic(s):
    share = s["arm"]=="normalize"
    counts = dict(visited=30,depth=7,binders=1,scopes=2,eligible=4,distinct=3,hits=1,
                  reused=int(share),mismatches=0)
    first = f"normalize some (ResidualCases.application) sharing={str(share).lower()} "+json.dumps(counts)
    lines = [f"'ResidualCases.{k}' depends on axioms: [propext]" for k in a.roots(s)]
    lines += [f"projection {m} declarations=3 directImports=2" for m in a.reviewed(s)]
    lines.append(f"checked {s['case']} {s['size']} {s['arm']} {a.procedure(s)}")
    return first,"\n".join(lines)


class TestSelector(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix = p.cov.policies()[1]
        cls.slots = R.base_slots(cls.matrix)
        cls.series = list(cls.slots.values())
        cls.deps = R.support()

    def proposals(self,slots=None,routes=None):
        return R.proposals(HERE,dict(commit="b"*40),slots or self.slots,routes,self.matrix,FAKE)

    def test_roster(self):
        jobs,missing = self.proposals()
        self.assertEqual(missing,{})
        self.assertEqual(len({job["output"] for job in jobs.values()}),12)
        self.assertEqual(list(jobs),list(self.slots))
        routes = {k:dict(command=p.key(job),ordinal=0,wave=i,output=job["output"])
                  for i,(k,job) in enumerate(jobs.items(),1)}
        self.assertEqual(jobs,self.proposals(routes=routes)[0])
        first,second = list(jobs)[:2]
        for f in ("wave","ordinal","command","output"):
            drift = deepcopy(routes)
            drift[second][f] = 1 if f=="ordinal" else drift[first][f]
            with self.assertRaises(ValueError):
                self.proposals(routes=drift)
        for f in ("arm","trial","case","size","policy","lane","controls","replay","cohort","input","order"):
            drift = deepcopy(self.slots)
            drift[first][f] = []
            with self.assertRaises(ValueError):
                self.proposals(slots=drift)
        with self.assertRaises(ValueError):
            self.proposals(slots=dict(reversed(list(self.slots.items()))))
        with self.assertRaises(ValueError):
            R.sources(self.series[:-1])
        self.assertTrue(set(a.PINS)<=set(R.sources(self.series)))
        paired = dict(self.slots,extra=dict(self.series[-1],protocol="paired"))
        self.assertIn("extra",self.proposals(slots=paired)[1])
        with patch.dict(a.PINS,{a.CORE:"0"*64}), self.assertRaises(ValueError):
            R.support()

    def test_scope(self):
        common = {}
        jobs = self.proposals()[0]
        for key,s in self.slots.items():
            texts,case,files=R.recipe(HERE,s,self.deps)
            self.assertEqual(list(texts),[*a.reviewed(s),a.AUDIT])
            self.assertTrue(set(a.PINS)<=set(files))
            self.assertEqual(list(R.controls(s)),s["controls"])
            self.assertEqual(list(R.endpoints(s)),s["replay"])
            self.assertIn("SpecialInput.lean",jobs[key]["argv"][-1])
            sk,rule,rows,active,checks,audit=(texts[k] for k in
                (a.SKELETON,a.PLAN,a.TABLE,a.INPUT,a.PROBES,a.AUDIT))
            tag=(s["case"],s["size"])
            goal = active.partition("theorem application : ")[2].partition(" := by")[0]
            self.assertEqual(common.setdefault(tag,(sk,rows,goal,checks.split("namespace",1)[1])),
                             (sk,rows,goal,checks.split("namespace",1)[1]))
            self.assertIn("∀ i k vs m, interpret",sk)
            self.assertIn("∀ (P : Assertion) hist post",sk)
            self.assertIn("q.key,q.position,q.path",sk)
            self.assertIn(f"sites.length = {s['size']}",sk)
            self.assertIn(f"rows.length = {s['size']}",rows)
            self.assertNotIn("sorry","".join(texts.values()))
            self.assertIn("cpp_residual%",rows)
            self.assertIn("checkParts env",audit)
            self.assertIn("unless ← Meta.isDefEq t.type",audit)
            self.assertIn("expected literal rows",audit)
            k = case["order"].index(a.INPUT)
            self.assertEqual(case["order"].index(a.TABLE)<k,a.table(s))
            self.assertEqual(a.FW+"Mode" in case["order"][:k],a.table(s))
            self.assertEqual("import SpecialTable" in active,a.table(s))
            self.assertEqual("compiled built" in active,a.table(s))
            self.assertEqual("direct rfl" in active,not a.table(s))
            self.assertEqual("cpp_share_terms" in active,s["arm"]=="normalize")
            self.assertEqual(rule.count("\ntheorem "),1)
            self.assertIn("theorem "+a.procedure(s),rule)
            self.assertEqual(sk.count(".evaluating"),3 if tag==("erase",8) else 0)
            self.assertIn("q with form := ."+("loop" if tag[0]=="queue" else "branch"),checks)
            self.assertIn("List.length_map",checks)
            expected=[0,4] if tag==("queue",8) else [0]
            self.assertEqual(a.guards(s),expected)
            mask=re.search(r"rows.map isTest = \[([a-z,]+)\]",checks)[1].split(",")
            self.assertEqual(mask,["true" if j in expected else "false" for j in range(tag[1])])
            for i in expected:
                self.assertIn(f"theorem guard{i} : Guarded",checks)
                self.assertIn(f"theorem missing{i} (k : Code)",checks)
                self.assertIn(f"theorem badPlan{i} : ¬ Correct",checks)
            for names in R.controls(s).values():
                for name in names:
                    self.assertIn(name,audit)
        self.assertEqual(len(common),4)

    def test_reports(self):
        for s in self.series:
            first,check=synthetic(s)
            observed=a.observation(s,first,check)
            self.assertEqual(observed["tableRole"],"positive" if a.table(s) else "control")
            for omit in check.splitlines():
                with self.assertRaises(ValueError):
                    a.observation(s,first,check.replace(omit,""))
            for malformed in (first+"\n"+first,first+"\nextra","",first.replace("application","sibling"),
                              first.replace("sharing=","never="),first.replace('"hits": 1','"hits": 0'),
                              first.replace('"hits": 1','"hits": 0, "hits": 1'),
                              first.replace('"depth": 7','"depth": false')):
                with self.assertRaises(ValueError):
                    a.observation(s,malformed,check)
            for bad in (check+"\n"+check,check+"\nunexpected",check.replace("declarations=3","declarations=0"),
                        check.replace("propext","sorryAx"),check.replace("checked ","checked different ")):
                with self.assertRaises(ValueError):
                    a.observation(s,first,bad)

    def test_independent_clocks(self):
        jobs = self.proposals()[0]
        for key,s in self.slots.items():
            job = jobs[key]
            folder = HERE/job["output"]
            _,case,_ = R.recipe(folder,s,self.deps)
            ctx = dict(case=case,system=FAKE,limits=R.LIMITS)
            steps = list(R.steps(folder,ctx))
            anchor, = [q for q in steps if q["name"]=="compile-"+a.INPUT]
            self.assertEqual((anchor["argv"],anchor["env"]),(job["argv"],job["env"]))
            self.assertEqual(steps[-1]["name"],"fresh-input")
            names = [q["name"] for q in steps]
            self.assertLess(names.index("compile-"+a.SKELETON),names.index("compile-"+a.INPUT))
            self.assertEqual(names.index("compile-"+a.TABLE)<names.index("compile-"+a.INPUT),a.table(s))
            rows = [(m,dict(startNs=2*i+1,endNs=2*i+2,userUs=1,systemUs=1,peakKiB=1))
                    for i,m in enumerate(names)]
            total = R.summarize(case,rows,1,len(rows)*2)
            self.assertIn(a.TABLE,total["builds"])
            self.assertEqual(total["stages"]["replay"]["commands"],3)
            self.assertEqual(total["stages"]["application"]["commands"],1)
            for missing in ("compile-"+a.TABLE,"compile-"+a.INPUT,"fresh-input"):
                with self.assertRaises(ValueError):
                    R.summarize(case,[q for q in rows if q[0]!=missing],1,len(rows)*2)

    def test_partition(self):
        for s in self.series:
            texts,case,files = R.recipe(HERE,s,self.deps)
            raw=dict(wholeFiles={k:1 for k in files},generated={k:p.n.lex(v,".lean") for k,v in texts.items()},
                     translated={k:2 for k in case["native"]},generatedBytes=100)
            bill=R.prices(case,s,texts,raw)
            self.assertEqual(sum(bill["tokens"].values()),bill["allTokens"])
            role="projectedSupport" if a.table(s) else "projectedReview"
            self.assertIn("SpecialTable.lean",bill["byStage"][role])
            self.assertEqual(bill["matrixCharges"]["residual-declarations"]["tokens"],raw["generated"][a.TABLE])
            self.assertEqual(bill["positiveOrder"][-1],a.INPUT)
            for k in (a.CORE,a.PROGRAMS):
                self.assertTrue(any(k in v for v in bill["byStage"].values()))
            raw["generated"][a.TABLE]-=1
            with self.assertRaises(ValueError):
                R.prices(case,s,texts,raw)


if __name__=="__main__":
    unittest.main()
