"""Only the public matrix, source graph and synthetic receipts. No tool invocations."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch


def block(event,args):
    if event in ("os.system","os.fork","os.posix_spawn","os.exec","subprocess.Popen","socket.connect"):
        raise AssertionError("unexpected subprocess or connection")


if __name__=="__main__":
    sys.addaudithook(block)

HERE=Path(__file__).resolve().parent
BASE=Path.cwd()/"verification/deterministic"
sys.path[:0]=[str(HERE),str(BASE)]
import b1_certificate as c
from b1_certificate import runner as r
p=c.t.p
MATRIX=json.loads((BASE/"matrix/plan.json").read_text())
ROOT=Path("/synthetic")
SYSTEM=dict(roots=["/sdk"],tools={"lean":{"path":"/bin/lean"},"clang":{"path":"/bin/clang++"}})


def synthetic(s,code):
    ack=["'"+n+"' depends on axioms: [propext, Quot.sound]" for n in r.roots(s)]
    ack+=["matched "+r.target(s)]
    ack+=[f"projected {m} declarations=10 imports=2 bodies=9 occurrences=31" for m in list(code)[:-1]]
    ack+=["checked certificate "+s["case"]+" "+s["arm"]]
    return "\n".join(ack)+"\n"


class Comparisons(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.slots=r.base_slots(MATRIX)
        deps=r.support()
        cls.cases=[(s,*r.recipe(ROOT,s,deps)) for s in cls.slots.values()]

    def test_owner_order(self):
        slots=self.slots
        self.assertEqual([(s["case"],s["arm"]) for s in slots.values()],
            [(f,k) for f in ("queue","next-code") for k in ("native-tactics","internal-trace")])
        def proposed(routes=None,rows=slots):
            return r.proposals(ROOT,dict(commit="d"*40),rows,routes,MATRIX,SYSTEM)
        jobs,missing=proposed()
        self.assertEqual((len(jobs),len(missing)),(4,0))
        routes={}
        for i,(key,job) in enumerate(jobs.items()):
            self.assertEqual(job["keys"],[key])
            self.assertEqual(job["argv"][-1],str(ROOT/job["output"]/"CertInput.lean"))
            routes[key]=dict(command=p.key(job),ordinal=0,output=job["output"],wave=i+1)
        self.assertEqual(proposed(routes),(jobs,{}))
        k,j,*_=jobs
        for mutation in [dict(command=routes[j]["command"]),dict(output=routes[j]["output"]),
                         dict(ordinal=1),dict(wave=2)]:
            with self.assertRaises(ValueError):
                proposed({**routes,k:dict(routes[k],**mutation)})
        with self.assertRaises(ValueError):
            proposed(rows={**slots,k:dict(slots[k],arm="internal-trace")})
        with self.assertRaises(ValueError):
            proposed(rows=dict(reversed(list(slots.items()))))
        extra,missing=proposed(rows={**slots,"slot/paired":dict(slots[k],protocol="paired")})
        self.assertEqual((extra,list(missing)),(jobs,["slot/paired"]))

    def test_positive_scope(self):
        evidence={}
        for s,code,case,files in self.cases:
            info=r.evidence(s,code)
            fields=(info["obligationType"],info["operationText"])
            self.assertEqual(evidence.setdefault(s["case"],fields),fields)
            self.assertEqual(list(info["roles"]),s["replay"])
            self.assertEqual(list(info["controls"]),s["controls"])
            self.assertTrue(set(c.PINS)<=set(files))
            selected=p.links.restrict(c.INPUT,case["graph"],{})
            self.assertEqual(set(selected["graph"])&set(code),{c.INPUT})
            self.assertEqual(c.PURE in selected["order"],c.trace(s))
            self.assertEqual(c.PROPOSE in case["order"],c.trace(s))
            self.assertNotIn(c.PURE+"Hints",selected["graph"])
            self.assertNotIn("PureHints",code[c.INPUT])
            self.assertNotIn("native_decide","".join(code.values()))
            self.assertIn("Lean.ofReduceBool",code[c.AUDIT])
            self.assertIn("Lean.ofReduceNat",code[c.AUDIT])
            self.assertIn("Lean.trustCompiler",code[c.AUDIT])
            self.assertIn("Control.replacement",code[c.AUDIT])
            self.assertEqual("Hints." in code.get(c.PROPOSE,""),c.trace(s))
            for term in ("Trace","Native","Certified","Replay"):
                self.assertNotIn("tests.framework.pure."+term,case["graph"])
            for mod in [c.PURE+"Hints",c.REJECT,c.AUDIT]:
                with self.assertRaises(ValueError):
                    r.scope(s,case,dict(selected,graph={**selected["graph"],mod:{}}))
            with self.assertRaises(ValueError):
                r.scope(s,dict(case,graph={**case["graph"],"tests.framework.pure.Native":{}}),selected)
            for n in ("CertInput","CertReject","CertAudit"):
                with self.assertRaises(ValueError):
                    r.evidence(s,{**code,n:""})
        self.assertNotEqual(*evidence.values())

    def test_rejections(self):
        for s,code,case,_ in self.cases:
            audit=synthetic(s,code)
            check=lambda message:r.reports(case,s,code,{c.AUDIT:message})
            obs=check(audit)
            self.assertEqual(obs["evidence"]["traceNodes"],
                             {"signedProof":6,"turnProof":8} if c.linear(s) else {"regular":5,"wrap":9})
            for kind,names in r.controls(s).items():
                if kind.startswith("audit:"):
                    continue
                for name in names:
                    self.assertIn(name,obs["assumptions"])
                    self.assertIn("theorem "+name.split(".")[-1],code[c.REJECT])
                    with self.assertRaises(ValueError):
                        check("\n".join(line for line in audit.splitlines() if name not in line))
            for revised in [audit.replace("propext","Lean.ofReduceBool"),audit.replace("propext","sorryAx"),
                    audit.replace("matched ","matched other."),audit+"checked certificate\n",
                    audit.replace("checked certificate","checked pure"),audit.replace("bodies=9","bodies=29"),
                    audit.replace("CertReject ","other "),audit.replace(c.NS+".obligation",c.NS+".swap")]:
                with self.assertRaises(ValueError):
                    check(revised)
            with self.assertRaises(ValueError):
                r.reports(case,s,code,{c.AUDIT:audit,c.INPUT:"warning"})

    def test_full_charges(self):
        for s,code,case,paths in self.cases:
            raw=dict(wholeFiles={f:2 for f in paths},generated={m:p.n.lex(src,".lean") for m,src in code.items()},
                     translated={},generatedBytes={m:16 for m in code})
            bill=r.prices(case,s,code,raw)
            self.assertEqual(list(bill["matrixViews"]),r.CHARGES)
            self.assertEqual(sum(bill["tokens"].values()),sum(raw["generated"].values())+len(paths)*2)
            self.assertEqual(bill["tokens"]["application"],raw["generated"][c.INPUT])
            self.assertEqual(bill["throughInput"][-1],c.INPUT)
            self.assertEqual(c.PURE in bill["throughInput"],c.trace(s))
            self.assertEqual(c.PROPOSE in bill["matrixViews"]["trace-rules"],c.trace(s))
            self.assertIn("examples/library/queue.hpp",bill["byStage"]["nativeSource"])
            self.assertIn("examples/library/conversion.hpp",bill["byStage"]["nativeSource"])
            for m in code:
                mutation=deepcopy(raw)
                mutation["generated"][m]-=1
                with self.assertRaises(ValueError):
                    r.prices(case,s,code,mutation)
            del raw["wholeFiles"]["Theseus/Framework/Pure.lean"]
            with self.assertRaises(ValueError):
                r.prices(case,s,code,raw)

    def test_wrong_pin(self):
        with patch.dict(r.PINS, {c.DIR+"Certified.lean":"f"*64}):
            with self.assertRaises(ValueError):
                r.support()


if __name__=="__main__":
    unittest.main()
