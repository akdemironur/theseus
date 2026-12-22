"""Static rendering and invented receipt controls. Never call a tool or draw an input."""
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
from b1_modes import invocation as q, views as a
import test_b1_mode_protocol as fixture


def declaration(text):
    return json.dumps(text,sort_keys=True,separators=(",",":"))+"\n"


def metadata(profile,name):
    if profile is not q or name not in ("Use","Linked"):
        return ""
    main="Campaign.Job."
    if name=="Use":
        return declaration(dict(schema="theseus.invoke/1",root="Campaign.Job",fuel=1200,proof="checked",
                                replay="leanchecker -v",install="required",declarations=[main+n for n in
                                  "caller selected body linked lookup witness".split()]))
    sibling=["Theseus.Applications.Bounded."+n for n in "construct pop size destroy".split()]
    return declaration(sibling)+declaration(dict(schema="theseus.invoke/1",root="Campaign.Job",
                                                 install="closed",declarations=[main+n for n in
                                                   "installed verified safe outcome".split()]))


def fake(profile,index,mutate=lambda name,s:s):
    with patch.object(fixture,"HERE",HERE):
        return fixture.synthetic(profile,index,lambda tag,v:mutate(tag,metadata(profile,tag)+v))


class Generated(unittest.TestCase):
    def test_roles(self):
        catalog=b.catalog(json.loads((V/"matrix/plan.json").read_text()))
        self.assertEqual(list(b.PROFILES),[n for n,row in catalog.items() if row["registration"]])
        keys=set(b.keys(q.MODE)+b.keys(a.MODE))
        self.assertEqual(len(keys),10)
        self.assertEqual(len({p.SEED for p in b.PROFILES.values()}),len(b.PROFILES))
        for m in [a,q]:
            self.assertIs(b.PROFILES[m.MODE],m)
            self.assertTrue(set(m.FILES)<=set(b.inputs()))
            self.assertEqual(m.ORDER["Witness"],["Program"])
            self.assertEqual(set(m.ORDER),set(b.replay.TARGETS[m.FAMILY].split()))
            seen=set()
            for v in m.EDGES:
                case,cpp,roles=m.generate(v)
                self.assertNotIn(cpp,seen)
                seen.add(cpp)
                self.assertEqual([case["shape"],case["n"],case["k"]],list(v))
                self.assertEqual(list(roles),list(m.ORDER)[1:])
                self.assertEqual(m.HEADER,cpp.split('"')[1])
                for name,src in roles.items():
                    imports=set(re.findall(r"^import (\S+)$",src,re.M))
                    self.assertFalse(imports-set(m.SDK)-set(m.ORDER[name])-{"Lean"})
                    out=metadata(m,name)+fixture.text_reports(m,name)
                    self.assertEqual(len(b.reports(m,name,src,out)),len(m.REPORTS[name][1]))
                self.assertNotIn("Witness",roles["Linked" if m is q else "Link"])
                self.assertTrue(set(m.CHECKS[3:])<={n for ns,items in m.REPORTS.values() for n in items})
            for bad in [(True,0,1),(-1,0,1),(0,0,-1),(0,0,True),(0,241,1),(202,0,4)]:
                with self.assertRaises(ValueError):
                    m.generate(bad)

    def test_open_queue(self):
        rows=[(s,n,k) for s in range(192) for n in [0,240] for k in range(1,5)]
        q.diversity(rows)
        with self.assertRaises(ValueError):
            q.diversity([r for r in rows if r[0]<128])
        for v in rows:
            gen=q.library().campaign.Case(q.FAMILY,*v).library()
            expected=q.oracle(v)
            cpp=q.client(gen,expected)
            self.assertNotEqual(cpp,gen.source())
            self.assertIn(f"  if (!q.try_push({v[1]+5})) return 1;",cpp)
            self.assertEqual(cpp.count("  if ("),v[2]+1)
            self.assertLessEqual(expected["allowed"][0],245)
        case,src,roles=q.generate(q.EDGES[0])
        self.assertEqual(q.oracle(q.EDGES[0])["allowed"],[5])
        self.assertEqual(roles["Use"].count("cpp_invoke Job"),1)
        self.assertEqual(roles["Linked"].count("cpp_install Job"),1)
        self.assertNotIn("QueueAPI",roles["Use"])
        self.assertNotIn("Job.witness",roles["Witness"])
        self.assertIn("Framework.Invoke.Store.check",roles["Audit"])
        self.assertIn("Framework.Borrowed.Effect.output",roles["Audit"])
        self.assertIn("Framework.Borrowed.Effect.observe",q.generate(q.EDGES[1])[2]["Audit"])
        self.assertEqual(q.prefix("Use"),metadata(q,"Use"))
        self.assertEqual(q.prefix("Linked"),metadata(q,"Linked"))
        row,events=fake(q,7)
        self.assertEqual(row["observations"]["fixed"],3)
        self.assertNotIn("/Witness",events["Use"]["env"]["LEAN_PATH"])
        self.assertIn("/Use",events["Linked"]["env"]["LEAN_PATH"])
        self.assertNotIn("/Linked",events["Witness"]["env"]["LEAN_PATH"])
        self.assertIn("stale-header",events)
        self.assertEqual(sum(map(len,row["reports"].values())),15)

    def test_two_lists(self):
        rows=[(s,n,k) for s in range(4) for n in [0,1,117,230] for k in range(9)]
        a.diversity(rows)
        with self.assertRaises(ValueError):
            a.diversity([v for v in rows if v[2]!=0])
        for v in rows:
            old=a.library().campaign.Case(a.FAMILY,*v).library()
            model=a.oracle(v)
            client=a.ordered(old,model)
            self.assertLess(client.source().index("b.push_front"),client.source().index("a.push_front"))
            self.assertEqual(old.spec()["allowed"],model["allowed"])
            self.assertNotEqual(old.spec()["inventory"],model["inventory"])
            self.assertNotEqual(old.projection(),client.projection())
            self.assertLessEqual(model["allowed"][0],254)
        case,src,roles=a.generate(a.EDGES[1])
        self.assertNotIn("Application",roles["Witness"])
        self.assertNotIn("ChainAPI",roles["Open"])
        self.assertIn("cpp_client",roles["Open"])
        self.assertIn("exact ChainView.reverseDerived link",roles["Link"])
        self.assertNotIn("Applications.Nodes.reverse link",roles["Link"])
        self.assertIn("⟨1,254⟩",roles["Link"])
        self.assertIn("⟨4,238⟩",roles["Link"])
        self.assertIn("priorOrder",roles["Checks"])
        row,events=fake(a,3)
        self.assertEqual(row["spec"]["inputs"],[42]*4)
        self.assertEqual(row["observations"]["native"],[42]*4)
        self.assertNotIn("/Link",events["Open"]["env"]["LEAN_PATH"])
        self.assertIn("/Open",events["Link"]["env"]["LEAN_PATH"])
        self.assertNotIn("/Link",events["Witness"]["env"]["LEAN_PATH"])
        self.assertEqual(events["all"]["argv"][3],str(a.NODES))
        self.assertEqual(sum(map(len,row["reports"].values())),15)

    def test_rejections(self):
        for profile,tag,change in [
            (q,"Use",lambda s:s.replace("1200","1201")),
            (q,"Use",lambda s:s.replace("required","closed")),
            (q,"Use",lambda s:s.replace("Job.selected","Job.body")),
            (q,"Linked",lambda s:s.replace("Bounded.pop","Bounded.push")),
            (q,"Linked",lambda s:"\n".join(s.splitlines()[1:])+"\n"),
            (q,"Linked",lambda s:"\n".join([s.splitlines()[1],s.splitlines()[0],*s.splitlines()[2:]])+"\n"),
            (q,"Audit",lambda s:s.replace("Campaign.wrongKey","Campaign.wrongKeyX")),
            (a,"Witness",lambda s:s.replace("propext","unauthorized")),
            (a,"Checks",lambda s:s+s),
            (a,"native",lambda s:"0\n"*4),
            (a,"all",lambda s:s.replace("complete","incomplete"))]:
            with self.subTest(role=tag),self.assertRaises(ValueError):
                fake(profile,1,lambda k,v:change(v) if k==tag else v)


if __name__=="__main__":
    unittest.main()
