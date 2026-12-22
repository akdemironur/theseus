"""Process-free projections of the two registered public comparisons."""
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch


def no_launch(event,args):
    if event in {"os.system","os.fork","os.posix_spawn","os.exec","subprocess.Popen","socket.connect"}:
        raise AssertionError(event)


if __name__=="__main__":
    sys.addaudithook(no_launch)

HERE=Path(__file__).resolve().parent
BASE=Path.cwd()/"verification/deterministic"
sys.path[:0]=[str(HERE),str(BASE)]
import b1_counters as counters
import b1_map as mapping

p=mapping.t.p
ROOT=Path("/synthetic")
MATRIX=json.loads((BASE/"matrix/plan.json").read_text())
SYSTEM=dict(roots=["/sdk"],tools={"lean":{"path":"/bin/lean"},"clang":{"path":"/bin/clang++"}})


def synthetic(r,s,texts):
    lines=["'"+k+"' depends on axioms: [propext]" for k in r.roots(s)]
    lines.append("matched "+r.target(s))
    lines.extend(f"projected {m} declarations=11 imports=3 bodies=9 occurrences=72" for m in list(texts)[:-1])
    lines.append("checked "+" ".join(s[k] for k in ("row","case","arm")))
    return "\n".join(lines)+"\n"


class Comparisons(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.adapters=(mapping.runner,counters.runner)
        cls.cases=[]
        for r in cls.adapters:
            deps=r.support()
            for s in r.base_slots(MATRIX).values():
                cls.cases.append((r,s,*r.recipe(ROOT,s,deps)))

    def test_scope(self):
        self.assertEqual(len(self.cases),8)
        for r in self.adapters:
            slots=r.base_slots(MATRIX)
            def propose(routes=None,rows=slots):
                return r.proposals(ROOT,dict(commit="a"*40),rows,routes,MATRIX,SYSTEM)
            jobs,missing=propose()
            self.assertEqual((list(jobs),missing),(list(slots),{}))
            routes={}
            for i,(key,job) in enumerate(jobs.items()):
                self.assertEqual(job["keys"],[key])
                self.assertEqual(job["argv"][-1],str(ROOT/job["output"]/(r.MEASURED+".lean")))
                routes[key]=dict(command=p.key(job),ordinal=0,output=job["output"],wave=i+1)
            self.assertEqual(propose(routes),(jobs,{}))
            k,l,*_=jobs
            for edit in [dict(ordinal=1),dict(wave=2),dict(command=routes[l]["command"]),dict(output=routes[l]["output"])]:
                with self.assertRaises(ValueError):
                    propose({**routes,k:dict(routes[k],**edit)})
            with self.assertRaises(ValueError):
                propose(rows=dict(reversed(list(slots.items()))))
            with self.assertRaises(ValueError):
                propose(rows={**slots,k:dict(slots[k],case=slots[l]["arm"])})
            promoted=dict(slots[k],protocol="paired")
            extra,missing=propose(rows={**slots,"slot/confirm":promoted})
            self.assertEqual((list(extra),list(missing)),(list(jobs),["slot/confirm"]))
            with patch.dict(r.PINS,{next(iter(r.PINS)):"0"*64}),self.assertRaises(ValueError):
                r.support()

    def test_isolation_and_same_goals(self):
        links={}
        for r,s,code,case,files in self.cases:
            who=s["case"]
            info=r.evidence(s,code)
            self.assertTrue(set(r.PINS)<=set(files))
            self.assertEqual(list(r.controls(s)),s["controls"])
            self.assertEqual(list(r.endpoints(s)),s["replay"])
            self.assertEqual(links.setdefault(who,code[r.MEASURED]),code[r.MEASURED])
            positive=p.links.restrict(r.MEASURED,case["graph"],case["native"])
            self.assertEqual(set(positive["order"])&set(code),{r.MEASURED,list(code)[0]})
            self.assertFalse(any(marker in "".join(code.values()) for marker in ("sorry","native_decide","admit")))
            if s["row"]=="map":
                self.assertEqual(sorted(case["native"]),sorted(mapping.NATIVE))
                self.assertTrue(set(mapping.NATIVE)<=set(positive["order"]))
                for name,unit in case["native"].items():
                    expected=p.n.phases.generate.UNITS[name]
                    self.assertEqual(unit["files"],expected.sources())
                    self.assertEqual(unit["flags"],expected.command(Path(name+".lean"))[6:])
                    self.assertEqual(unit["definition"],expected.name)
                    self.assertIn("--declarations",unit["flags"])
                    self.assertTrue(set(unit["files"])<=set(files))
                self.assertEqual(info["declarations"],37)
                self.assertTrue({"Shift","Blocks","LinkedShift","MappingReject"}.isdisjoint(positive["graph"]))
                self.assertEqual(info["target"],"Pair.clientBA" if who=="api-a" else "Pair.clientAB")
                self.assertIn("moved.link installed",code[r.MEASURED])
                expected="table.lookup" if mapping.manual(s) else "joined.embeddings.2.method"
                self.assertIn(expected,code[mapping.INPUT])
                self.assertIn("wrongArgument" if who=="api-a" else "missingDelete",code[mapping.PROBE])
                self.assertIn("¬ Edge shift",code[mapping.PROBE])
            else:
                self.assertEqual(info["total"],2 if who=="cell" else 4)
                self.assertEqual(info["enumerated"],0 if counters.manual(s) else 252)
                self.assertNotIn("Theseus.Framework.ProtocolCounters",case["graph"])
                self.assertNotIn("ProtocolCompare",case["graph"])
                self.assertEqual("Law.sound" in code[counters.INPUT],not counters.manual(s))
                self.assertIn("Verified.joined",code[r.AUDIT])
                self.assertIn(info["witness"],code[counters.PROBE])
                self.assertNotIn(info["witness"],code[counters.LINK])
                self.assertFalse(any(m.endswith(("CellWitness","FifoWitness")) for m in positive["graph"]))
            with self.assertRaises(ValueError):
                r.evidence(s,dict(code,**{list(code)[0]:""}))
        self.assertEqual(len(set(links.values())),4)

    def test_reports(self):
        for r,s,code,case,_ in self.cases:
            ok=synthetic(r,s,code)
            def check(log):
                return r.reports(case,s,code,{r.AUDIT:log})
            read=check(ok)
            self.assertEqual(read["target"],r.target(s))
            self.assertEqual(list(read["assumptions"]),r.roots(s))
            self.assertIn(r.MEASURED,read["positive"])
            self.assertIn(list(code)[2],read["downstream"])
            for group in r.controls(s).values():
                for theorem in group:
                    self.assertIn("theorem "+theorem.split(".")[-1],code[list(code)[2]])
                    with self.assertRaises(ValueError):
                        check("\n".join(line for line in ok.splitlines() if theorem not in line))
            for bad in (ok.replace("propext","sorryAx"),ok.replace("propext","Lean.ofReduceNat"),
                        ok.replace("matched ","matched foreign."),ok.replace("bodies=9","bodies=99"),
                        ok.replace("checked ","checked other "),ok+ok,ok+"warning\n"):
                with self.assertRaises(ValueError):
                    check(bad)
            with self.assertRaises(ValueError):
                r.reports(case,s,code,{r.AUDIT:ok,r.MEASURED:"unexpected output"})

    def test_accounting(self):
        for r,s,code,case,files in self.cases:
            raw=dict(wholeFiles={f:5 for f in files},generated={m:p.n.lex(text,".lean") for m,text in code.items()},
                     translated={m:7 for m in case["native"]},generatedBytes={m:99 for m in code})
            bill=r.prices(case,s,code,raw)
            self.assertEqual(list(bill["matrixViews"]),r.CHARGES)
            self.assertEqual(bill["allTokens"],sum(raw["generated"].values())+5*len(files)+7*len(case["native"]))
            self.assertEqual(bill["tokens"]["application"],raw["generated"][r.MEASURED])
            self.assertEqual(bill["throughInput"][-1],r.MEASURED)
            self.assertNotIn(list(code)[2],bill["throughInput"])
            self.assertTrue(all(bill["matrixViews"].values()))
            for col in ("generated","translated","wholeFiles"):
                if raw[col]:
                    with self.assertRaises(ValueError):
                        r.prices(case,s,code,dict(raw,**{col:{}}))
            with self.assertRaises(ValueError):
                r.prices(case,s,code,dict(raw,generated=dict(raw["generated"],**{r.MEASURED:2})))


if __name__=="__main__":
    unittest.main()
