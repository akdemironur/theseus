"""Offline rendering and simulated receipt checks for the guarded list and queue adapters."""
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
from b1_modes import spatial as s, adapters as a
import test_b1_mode_protocol as fixture


def fake(p,index,mutate=lambda tag,out:out):
    def recorded(tag,out):
        if p is a and tag=="Audit":
            out=("adapter missing Theseus.Library.Queue.ConstructWith 0\n"
                 "adapter ambiguous Theseus.Library.Queue.ConstructWith 2\n")+out
        return mutate(tag,out)
    with patch.object(fixture,"HERE",HERE):
        return fixture.synthetic(p,index,recorded)


class Roles(unittest.TestCase):
    def test_registration(self):
        table=b.catalog(json.loads((V/"matrix/plan.json").read_text()))
        self.assertEqual(list(b.PROFILES),[n for n,r in table.items() if r["registration"]])
        self.assertEqual(len({p.SEED for p in b.PROFILES.values()}),len(b.PROFILES))
        self.assertEqual(len(set(b.keys(s.MODE)+b.keys(a.MODE))),10)
        for p in (s,a):
            self.assertTrue(set(p.FILES)<=set(b.inputs()))
            self.assertIs(b.PROFILES[p.MODE],p)
            self.assertEqual(set(p.ORDER),set(b.replay.TARGETS[p.FAMILY].split()))
            with self.assertRaises(ValueError):
                p.diversity(p.EDGES[:1])
            for x in ((0,2),(0,True,2),(0,40.0,4),(0,20,9),(192,40,1)):
                with self.assertRaises(ValueError):
                    p.domain(x)
            sources=set()
            for v in p.EDGES:
                case,cpp,roles=p.generate(v)
                self.assertNotIn(cpp,sources)
                sources.add(cpp)
                self.assertEqual([case[k] for k in ("shape","n","k")],list(v))
                self.assertEqual(list(roles),list(p.ORDER)[1:])
                self.assertTrue(cpp.startswith('#include "'+p.HEADER+'"'))
                self.assertEqual(p.LOCAL,(p.HEADER,))
                self.assertEqual(p.FLAGS,("--link",p.HEADER))
                for role,text in roles.items():
                    imports=set(re.findall(r"^import (\S+)$",text,re.M))
                    self.assertFalse(imports-set(p.SDK)-set(p.ORDER[role])-{"Lean"})
                    self.assertEqual(p.REPORTS[role][1],re.findall(r"^#print axioms (\S+)$",text,re.M))

    def test_owner_guards(self):
        grid=list(product(range(4),(0,1,115,230),range(9)))
        s.diversity(grid)
        campaign=s.library().campaign
        for v in grid:
            shape,n,k=v
            obj=s.client(campaign.Case("list",*v))
            model=s.oracle(v)
            cpp=obj.source()
            pushes=re.findall(r"  (\w)\.push_front\((\d+)\);",cpp)
            self.assertEqual([x[0] for x in pushes],list(("ab","ba")[shape%2]))
            target,other=("ab","ba")[shape//2]
            self.assertIn(f"if ({target}.empty() && {other}.try_pop_front(out)) return 1;",cpp)
            self.assertIn(f"if ((!{target}.empty() && {target}.try_pop_front(out)) || {other}.try_pop_front(out)) return out;",cpp)
            first=next(i for i,(name,_) in enumerate(pushes) if name==target)
            self.assertEqual([int(pushes[first][1])],model["allowed"])
            self.assertEqual(obj.values[2],int(pushes[1-first][1]))
            self.assertEqual(model["inventory"],[["acquire",0],["acquire",1],
                                                 ["release",first],["release",1-first]])
            self.assertNotIn(model["allowed"][0],(n,1,2,obj.values[2]))
            self.assertEqual(obj.spec(),{k:model[k] for k in ("inventory","allowed")})
            self.assertEqual(model["receiver"],target)
            self.assertNotEqual(model["allowed"],s.oracle((shape^2,n,k))["allowed"])
            self.assertEqual(model["allowed"],s.oracle((shape^1,n,k))["allowed"])

    def test_guard_proofs(self):
        _,_,r=s.generate(s.EDGES[2])
        self.assertIn("fail_if_success cpp_reserve [@lendCell]",r["Open"])
        self.assertIn("cpp_reserve [@lendOutput, @lendCell]",r["Open"])
        self.assertIn("Take.rule call (Take.before select route.acquire)",r["Open"])
        self.assertIn("routed ⟨extract,restore⟩ owners",r["Open"])
        self.assertNotIn("Applications.Lists.pop",r["Open"])
        self.assertNotIn("ChainAPI",r["Open"])
        self.assertIn("caller body",r["Link"])
        self.assertIn("priorOrder",r["Checks"])
        self.assertIn("(``Take.restore,2)",r["Checks"])
        self.assertIn("Indexed.stale dead",r["Checks"])
        self.assertIn("(``Right.short,2),(``Right.more,1)",r["Checks"])
        self.assertNotIn("verified",r["Witness"])
        self.assertIn("AllocationTrace.Projection",r["Witness"])

    def test_fifo_scripts(self):
        grid=list(product(range(192),(0,240),range(1,5)))
        a.diversity(grid)
        campaign=a.library().campaign
        for v in grid:
            shape,n,k=v
            model=a.oracle(v)
            obj=a.client(campaign.Case("queue",*v),model)
            steps=model["operations"]
            src=obj.source().splitlines()
            self.assertEqual(len(steps),k+2)
            self.assertEqual(steps[0],dict(push=None,accepted=False,out=n,post=[]))
            self.assertEqual(steps[1],dict(push=n+5,accepted=True,out=n,post=[n+5]))
            self.assertEqual(len(src),10+k)
            self.assertEqual(src[8+k],"  return "+("q.size();" if shape&2 else "out;"))
            for i,(line,test) in enumerate(obj.checks(),1):
                self.assertEqual(src[5+i],line)
                self.assertTrue(test.endswith(f", {6+i}, {line.rindex(' ')+2}, {i}⟩"))
            self.assertEqual(model["allowed"],[len(steps[-1]["post"]) if shape&2 else steps[-1]["out"]])
            self.assertTrue(all(len(o["post"])<=obj.capacity for o in steps))
            self.assertEqual(model["out_first"],bool(shape&1))
            self.assertNotEqual(src[6],f"  if (!q.try_push({n+5})) return 1;")
        with self.assertRaises(ValueError):
            a.client(campaign.Case("queue",*grid[0]),dict(a.oracle(grid[0]),operations=[]))

    def test_both_callers(self):
        for value in a.EDGES:
            _,_,r=a.generate(value)
            self.assertEqual(r["Use"].count("cpp_client"),1)
            self.assertEqual(r["Use"].count("verify spec entry"),1)
            self.assertIn("def result : Return := ."+("size" if value[0]&2 else "out")+f" {9+value[2]}",r["Use"])
            self.assertNotIn("QueueDescription",r["Use"])
            self.assertNotIn("Bounded.implementation",r["Linked"])
            for method in a.METHODS:
                self.assertIn(":= Applications.Bounded."+method+" ",r["Linked"])
            self.assertIn("rw [generatedEq]",r["Linked"])
            self.assertIn("constructor <;> adapter_pick pick [law4,law3,law2,law1,law0]",r["Linked"])
            for call in ("scripted","caller"):
                self.assertIn(":= "+call+" body",r["Linked"])
            self.assertIn("adapter_pick ambiguous",r["Audit"])
            self.assertIn("adapter_pick missing",r["Audit"])
            self.assertIn("queue := \"other\"",r["Audit"])
            self.assertNotIn("verified",r["Witness"])

    def test_events(self):
        for p,idx,expected in [(s,2,22),(a,3,20)]:
            row,steps=fake(p,idx)
            self.assertEqual(row["controls"],p.CHECKS)
            self.assertEqual(sum(map(len,row["reports"].values())),expected)
            answer,=p.oracle(p.EDGES[idx])["allowed"]
            self.assertEqual(row["observations"],dict(fixed=answer,complete=[answer],native=[answer]*4))
            self.assertNotIn("stale-selector",steps)
            for tag in ("stale-source","stale-header","changed-declaration"):
                self.assertIn(tag,steps)
                self.assertEqual(steps[tag]["exit"],1)
            self.assertNotIn("/Link",steps["Witness"]["env"]["LEAN_PATH"])
            self.assertNotIn("/Link",steps[list(p.ORDER)[1]]["env"]["LEAN_PATH"])
            self.assertEqual(steps["all"]["argv"][3],str(p.NODES))

    def test_rejections(self):
        for p,role,mutate in [
            (a,"Use",lambda v:v.replace("Campaign.scripted","Campaign.caller")),
            (a,"Linked",lambda v:v.replace("Campaign.bundle","Campaign.installed")),
            (a,"Audit",lambda v:v.replace("missing","ambiguous")),
            (a,"Audit",lambda v:v.replace("ConstructWith 0","ConstructWith 1")),
            (a,"Audit",lambda v:v.replace("ConstructWith 2","ConstructWith 0")),
            (a,"Audit",lambda v:v.replace("Queue.ConstructWith","Queue.Construct")),
            (a,"Audit",lambda v:v.split("\n",1)[1]),
            (a,"native",lambda v:"3\n"*4),
            (s,"Open",lambda v:v.replace("Campaign.restore","Campaign.extract")),
            (s,"Checks",lambda v:v.replace("Campaign.consumed","Campaign.unchanged")),
            (s,"Witness",lambda v:v.replace("propext","unknown")),
            (s,"Checks",lambda v:v+"warning: unverified\n"),
            (s,"all",lambda v:v.replace("complete","incomplete")),
            (s,"fixed",lambda v:"ok 7\n")]:
            with self.subTest(role=role),self.assertRaises(ValueError):
                fake(p,1,lambda tag,v:mutate(v) if tag==role else v)


if __name__=="__main__":
    unittest.main()
