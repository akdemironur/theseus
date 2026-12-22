"""Process-free source and receipt controls for generated specification and synthesis jobs."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch


def deny(event,_):
    if event.startswith(("subprocess.","os.system","os.exec","os.spawn","os.fork","os.posix_spawn","socket.")):
        raise AssertionError(event)


if __name__=="__main__":
    sys.addaudithook(deny)
HERE=Path(__file__).resolve().parent
V=Path.cwd()/"verification/deterministic"
sys.path[:0]=[str(HERE),str(V)]
import b1_modes as b
from b1_modes import specification as s, synthesis as h
import test_b1_mode_protocol as fixture


SAMPLE="auxiliary discovery 3 congruence=1 synthetic trace"
COMPLETE=SAMPLE+" raw heartbeats 2000\n"


def fake(profile,index,mutate=lambda name,v:v):
    def extras(tag):
        if profile is h and tag=="Link":
            return COMPLETE
        if profile is s and tag=="Audit":
            return s.prefix(tag,s.generate(s.EDGES[index])[2][tag])
        return ""
    with patch.object(fixture,"HERE",HERE),patch.object(h,"STAMP",sha256(SAMPLE.encode()).hexdigest()):
        return fixture.synthetic(profile,index,lambda tag,v:mutate(tag,extras(tag)+v))


class Roles(unittest.TestCase):
    def test_registration(self):
        catalog=b.catalog(json.loads((V/"matrix/plan.json").read_text()))
        self.assertEqual(list(b.PROFILES),[n for n,r in catalog.items() if r["registration"]])
        self.assertEqual(len({p.SEED for p in b.PROFILES.values()}),len(b.PROFILES))
        self.assertEqual(len(set(b.keys(s.MODE)+b.keys(h.MODE))),10)
        for p in (s,h):
            self.assertIs(b.PROFILES[p.MODE],p)
            self.assertTrue(set(p.FILES)<=set(b.inputs()))
            self.assertEqual(set(b.replay.TARGETS[p.FAMILY].split()),set(p.ORDER))
            for x in (p.EDGES[0][0:2],(True,4,2),(4,2,3),p.EDGES[0]+(3,)):
                with self.assertRaises(ValueError):
                    p.domain(x)
            seen=set()
            for v in p.EDGES:
                case,cpp,roles=p.generate(v)
                self.assertEqual([case[k] for k in ("shape","n","k")],list(v))
                self.assertNotIn(cpp,seen)
                seen.add(cpp)
                self.assertEqual(list(roles),list(p.ORDER)[1:])
                for name,text in roles.items():
                    imports=set(re.findall(r"^import (\S+)$",text,re.M))
                    self.assertFalse(imports-set(p.SDK)-set(p.ORDER[name])-{"Lean"})
                    self.assertEqual(p.REPORTS[name][1],re.findall(r"^#print axioms (\S+)$",text,re.M))
            with self.assertRaises(ValueError):
                p.diversity([p.EDGES[0]])

    def test_amount_and_guard(self):
        grid=list(product(range(4),range(2,21),range(1,8)))
        s.diversity(grid)
        for shape,n,k in grid:
            m=s.oracle((shape,n,k))
            price=m["amount"]
            reply=0 if n<m["guard"] else n-price
            self.assertEqual(m["allowed"],[reply])
            self.assertLess(reply,n)
            self.assertEqual(reply,max(n-price,0))
            self.assertEqual(reply!=max(0,n-k),bool(shape&2))
            self.assertNotEqual(reply,m["opposite"])
            self.assertEqual(m["guard"],price+(shape&1))
            self.assertEqual(m["taken"],n<m["guard"])
        low,high=(s.oracle(v) for v in s.EDGES[4:6])
        self.assertEqual(low["allowed"],high["allowed"])
        self.assertNotEqual(low["taken"],high["taken"])

    def test_typed_questions(self):
        statuses=["inconsistencyProved","excludedInput","permissionOnly","executionWitness",
                  "unreachableWithSibling","contractCounterexample","equivalentObservations","survivedInput"]
        for value in s.EDGES:
            _,cpp,r=s.generate(value)
            self.assertIn("int debit(int& credit)",cpp)
            self.assertIn("cpp_verify",r["Body"])
            self.assertIn("cpp_client",r["Caller"])
            self.assertIn("caller effect",r["Link"])
            self.assertNotIn("verified",r["Witness"])
            self.assertIn("Execution.witness",r["Witness"])
            self.assertIn("reachedSibling source",r["Witness"])
            self.assertIn("noEdge source",r["Witness"])
            audit=r["Audit"]
            self.assertIn('audit "absence"',audit)
            self.assertIn('audit "predicate"',audit)
            rows=[json.loads(v) for v in s.prefix("Audit",audit).splitlines()]
            self.assertEqual([x["status"] for x in rows],statuses)
            self.assertEqual([x["theorem"] for x in rows],
                             ["Campaign."+x for x in re.findall(r"^cpp_check_spec (\S+)",audit,re.M)])
            n=value[1]
            y,=s.oracle(value)["allowed"]
            self.assertEqual(rows[2]["query"],f"Test.permission {n} {n}")
            self.assertEqual(rows[3]["query"],f"Test.witness {n} {y}")
            self.assertEqual(rows[5]["query"],f"Test.counterexample {n} {y}")
            with self.assertRaises(ValueError):
                s.prefix("Audit",audit+audit)

    def test_lifetimes(self):
        grid=list(product(range(4),(0,1,117,230),range(9)))
        h.diversity(grid)
        for shape,n,k in grid:
            v=shape,n,k
            old=h.library().campaign.Case(h.FAMILY,*v).library()
            model=h.oracle(v)
            client=h.swapped(old,model)
            self.assertEqual(model["allowed"],[n+k*(3 if shape>=2 else 1)])
            self.assertNotEqual(client.source(),h.views.ordered(old,h.views.oracle(v)).source())
            self.assertIn("  IntList b;\n  IntList a;",client.source())
            self.assertEqual(model["inventory"][-1],["release",1])
            self.assertEqual(model["inventory"][:-2],old.spec()["inventory"][:-2])
            self.assertEqual(model["inventory"][-2:],old.spec()["inventory"][-2:][::-1])
        _,_,r=h.generate(h.EDGES[0])
        self.assertIn("cpp_aux_lookup",r["Link"])
        self.assertEqual(r["Link"].count("  cpp_aux\n"),1)
        self.assertIn("ChainCompare.realize discovered",r["Link"])
        self.assertIn("ChainCompare.divide discovered",r["Link"])
        self.assertIn("priorOrder",r["Checks"])
        self.assertNotIn("discovered",r["Witness"])
        self.assertNotIn("InferTurn",r["Open"])
        self.assertIn(h.STAMP,Path(h.PARSER).read_text())
        with self.assertRaises(ValueError):
            b.reports(h,"Link",r["Link"],COMPLETE+fixture.text_reports(h,"Link"))

    def test_observations(self):
        for p,idx,expect in [(s,5,28),(h,1,18)]:
            row,steps=fake(p,idx)
            self.assertEqual(row["controls"],p.CHECKS)
            self.assertEqual(sum(map(len,row["reports"].values())),expect)
            answer,=p.oracle(p.EDGES[idx])["allowed"]
            self.assertEqual(row["observations"],dict(fixed=answer,complete=[answer],native=[answer]*4))
            self.assertEqual("stale-header" in steps,p is h)
            self.assertIn("stale-source",steps)
            self.assertIn("changed-declaration",steps)
            self.assertNotIn("/Link",steps["Witness"]["env"]["LEAN_PATH"])
            self.assertNotIn("/Body",steps["Witness"]["env"]["LEAN_PATH"])
            self.assertEqual(steps["all"]["argv"][3],str(p.NODES))
        self.assertEqual(s.ORDER["Caller"],["Program","Facts"])
        self.assertEqual(h.ORDER["Open"],["Program"])

    def test_rejections(self):
        for p,name,change in [
            (s,"Audit",lambda v:v.replace("permissionOnly","executionWitness",1)),
            (s,"Audit",lambda v:v.replace("case.cpp:2:7","case.cpp:2:8")),
            (s,"Audit",lambda v:v.replace('"checked":true','"checked":false',1)),
            (s,"Audit",lambda v:v.split("\n",1)[1]),
            (s,"Witness",lambda v:v.replace("took","paid")),
            (s,"Caller",lambda v:"warning: ignored\n"+v),
            (s,"all",lambda v:v.replace("complete","incomplete")),
            (s,"native",lambda v:"0\n"*4),
            (h,"Link",lambda v:v.replace("3 congruence","2 congruence")),
            (h,"Link",lambda v:v.replace("2000","0")),
            (h,"Link",lambda v:v.replace("2000","2000000001")),
            (h,"Link",lambda v:v.replace("synthetic","warning: synthetic")),
            (h,"Link",lambda v:v.split("\n",1)[1]),
            (h,"Checks",lambda v:v.replace("staleWord","unknown")),
            (h,"Witness",lambda v:v.replace("propext","exceptional")),
            (h,"fixed",lambda v:"ok 0\n")]:
            with self.subTest(name=name),self.assertRaises(ValueError):
                fake(p,1,lambda tag,v:change(v) if name==tag else v)


if __name__=="__main__":
    unittest.main()
