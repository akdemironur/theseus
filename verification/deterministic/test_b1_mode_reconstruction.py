"""Offline rendering and simulated receipt checks for the reconstruction and lifetime projections."""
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
from b1_modes import reconstruction as s, lifetime as a
import test_b1_mode_protocol as fixture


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

    def test_guard_models(self):
        grid=list(product(range(6),(0,1,240),range(8)))
        s.diversity(grid)
        for val in grid:
            model=s.oracle(val)
            src=s.cpp(model)
            checks=re.findall(r"([ab])\.get\(\) != nullptr (&&|\|\|) ([ab])\.get",src)
            self.assertIn("new int("+str(val[1]+val[2])+")",src)
            examined=[]
            for l,op,r in checks:
                self.assertNotEqual(l,r)
                self.assertEqual((op=="&&" and l==r=="b") or (op=="||" and "b" in (l,r)),
                                 op=="||")
                stop=(l=="a") if op=="&&" else (l=="b")
                examined.append(l if stop else l+r)
            self.assertEqual(model["reads"],examined)
            self.assertEqual(model["demands"],sum(map(len,examined))+1)
            self.assertIn("return *b.get();",src)
            self.assertEqual(model["allowed"],[val[1]+val[2]])

    def test_recipe_roles(self):
        for j,val in enumerate(s.EDGES):
            _,_,r=s.generate(val)
            count=s.oracle(val)["demands"]
            self.assertEqual(fake_recipe(count),s.prefix("Open",r["Open"]))
            self.assertIn("cpp_recipe?",r["Open"])
            self.assertEqual(r["Open"].count("by_hand"),2)
            self.assertIn("cpp_reconstruct against",r["Open"])
            self.assertNotIn("Applications.Owner",r["Witness"])
            self.assertIn("check_recipe_rollback",r["Checks"])
            self.assertIn(f"(``MixOwner.checked,{count})",r["Checks"])
            self.assertIn("``Run.ret,``Run.branch",r["Checks"])
            self.assertNotIn("``Run.inner",r["Checks"])
            with self.assertRaises(ValueError):
                s.prefix("Open",r["Open"].replace("by_hand","0 => skip",1))

    def test_cleanup_models(self):
        grid=list(product(range(6),(0,1,240),range(8)))
        a.diversity(grid)
        for val in grid:
            model=a.oracle(val)
            src=a.cpp(model)
            x,y,z=map(int,re.findall(r"new int\((\d+)\)",src))
            self.assertTrue(0<=x<y<z<=255)
            self.assertIn("a = static_cast<UniqueInt&&>(b)",src)
            self.assertIn("throw *c.get();",src)
            self.assertIn("catch (int answer)",src)
            self.assertIn("return answer;",src)
            roots=[1,6]
            words=[["acquire",0],["acquire",1],["release",0]]
            next_slot=17+int("a = static_cast<UniqueInt&&>(a)" in src)
            self.assertIn("UniqueInt c(a.release())",src)
            roots.append(next_slot)
            slot=next_slot+6+1
            words.append(["acquire",2])
            if "UniqueInt d(" in src:
                roots.append(slot+3)
            if "UniqueInt d(" in src or "b.reset(nullptr)" in src:
                words.extend([["release",2],["release",1]])
            else:
                words.extend([["release",1],["release",2]])
            self.assertEqual(model["inputs"],[x,y,z])
            self.assertEqual(model["allowed"],[y])
            self.assertEqual(model["inventory"],words)
            self.assertEqual(model["blocks"],[2,7,slot])
            self.assertEqual(model["entries"],roots[::-1])

    def test_cleanup_proofs(self):
        for val in a.EDGES:
            model=a.oracle(val)
            _,src,r=a.generate(val)
            self.assertIn("unwindPlan spec.destroy",r["Open"])
            self.assertIn("retire d live sc rt room",r["Open"])
            self.assertIn("cleared.once target held",r["Open"])
            self.assertNotIn("OwnerRegistration",r["Open"])
            self.assertIn("caller implementation",r["Link"])
            self.assertIn("``Automatic.unwind,``Automatic.receive",r["Checks"])
            self.assertIn("entered.unique wrong",r["Checks"])
            self.assertNotIn("implementation",r["Witness"])
            refs=re.findall(r"\.(acquire|release) ⟨(\d+),false,1⟩",r["Witness"])
            self.assertEqual([[tag,model["blocks"].index(int(root))] for tag,root in refs],model["inventory"])
            roots=re.findall(r"\.entered ⟨⟨(\d+),0⟩",r["Witness"])
            self.assertEqual(list(map(int,roots)),model["entries"])
            self.assertIn("RollbackTrace.Walk program .fixed",r["Witness"])
            self.assertIn("AllocationTrace.Projection program .all",r["Witness"])

    def test_events(self):
        for p,idx,expected in [(s,2,15),(a,5,17)]:
            row,steps=fake(p,idx)
            self.assertEqual(row["controls"],p.CHECKS)
            self.assertEqual(sum(map(len,row["reports"].values())),expected)
            answer,=p.oracle(p.EDGES[idx])["allowed"]
            self.assertEqual(row["observations"],dict(fixed=answer,complete=[answer],native=[answer]*4))
            for tag in ("stale-source","stale-header","changed-declaration"):
                self.assertEqual(steps[tag]["exit"],1)
            for name in ("Open","Witness"):
                self.assertNotIn("/Link",steps[name]["env"]["LEAN_PATH"])
            self.assertEqual(steps["all"]["argv"][3],str(p.NODES))

    def test_rejections(self):
        for p,role,mutate in [
            (a,"Open",lambda v:v.replace("Campaign.unwindPlan","Campaign.retire")),
            (a,"Link",lambda v:v.replace("Campaign.linked","Campaign.safe")),
            (a,"Checks",lambda v:v.replace("Campaign.noLostOwner","Campaign.noDuplicate")),
            (a,"Witness",lambda v:v.replace("Campaign.entered","Campaign.disposal")),
            (a,"native",lambda v:"3\n"*4),
            (s,"Open",lambda v:v.replace('"path":[0,1]','"path":[0,0]')),
            (s,"Open",lambda v:v.replace('"manual":true','"manual":false')),
            (s,"Open",lambda v:v.replace('"children":0','"children":1')),
            (s,"Open",lambda v:v.replace('"route":null','"route":1')),
            (s,"Open",lambda v:v.split("\n",1)[1]),
            (s,"Checks",lambda v:v.replace("Campaign.recover","Campaign.caller")),
            (s,"Witness",lambda v:v.replace("propext","unknown")),
            (s,"Checks",lambda v:v+"warning: unverified\n"),
            (s,"all",lambda v:v.replace("complete","incomplete")),
            (s,"fixed",lambda v:"ok 7\n")]:
            with self.subTest(role=role),self.assertRaises(ValueError):
                fake(p,1,lambda tag,v:mutate(v) if tag==role else v)


def fake_recipe(count):
    rows=[dict(path=[],children=1,route=None,manual=False),
          dict(path=[0],children=count,route=None,manual=False)]
    for i in range(count):
        rows.append(dict(path=[0,i],children=0,manual=(i+1==count),route=None))
    return json.dumps(rows,sort_keys=True,separators=(",",":"))+"\n"


def fake(p,index,mutate=lambda tag,out:out):
    def recorded(tag,out):
        if p is s and tag=="Open":
            out=fake_recipe(s.oracle(p.EDGES[index])["demands"])+out
        return mutate(tag,out)
    with patch.object(fixture,"HERE",HERE):
        return fixture.synthetic(p,index,recorded)


if __name__=="__main__":
    unittest.main()
