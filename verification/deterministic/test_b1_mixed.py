"""Source projections and fabricated diagnostic controls. No live commands or earlier trials."""
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch
import json
import re
import sys
import unittest

def deny(event,_):
    if event in ("os.system","os.exec","os.fork","os.posix_spawn","subprocess.Popen","socket.connect"):
        raise AssertionError(event)


if __name__=="__main__":
    sys.addaudithook(deny)
D=Path(__file__).resolve().parent
sys.path[:0]=[str(D),str(Path.cwd()/"verification/deterministic")]
import b1_operators as o
import b1_mixed as m
import b1_projected_laws as law

b=law.b
FIXTURE=dict(roots=["/invented/lib"],tools={k:dict(path="/invented/bin/"+k)
             for k in ("lean","checker","importer","lake","clang")})
MATRIX=json.loads((b.ROOT/b.BASE/"matrix/plan.json").read_text())


def examples():
    for reader in (o.assign,m.assign):
        deps=reader.support()
        for slot in reader.base_slots(MATRIX).values():
            yield reader,slot,*reader.recipe(D,slot,deps)


def logs(reader,slot,texts,case):
    report={k:"" for k in case["order"]}
    for k,text in texts.items():
        for name in re.findall(r"^#print axioms (\S+)$",text,re.M):
            report[k]+=f"'{name}' depends on axioms: [propext]\n"
    args=slot["case"],slot["arm"]
    checks,types,_=reader.evidence(*args)
    report[reader.AUDIT]="\n".join(law.expectations(*args,checks,types))+"\n"
    return report


class Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.all=list(examples())
        cls.views={(s["case"],s["arm"]):src for _,s,src,_,_ in cls.all}

    def test_routes(self):
        outputs=set()
        for r in (m.assign,o.assign):
            slots=r.base_slots(MATRIX)
            self.assertEqual(len(slots),4)
            self.assertEqual(set(r.sources(list(slots.values()))),{path for a,s,t,g,f in self.all if a==r for path in f})
            def generate(which,approval=None):
                return r.proposals(D,dict(commit="a"*40),which,approval,MATRIX,FIXTURE)
            jobs,missing=generate(slots)
            self.assertEqual(list(jobs),list(slots))
            self.assertFalse(missing)
            routes={k:dict(command=b.key(j),ordinal=0,output=j["output"],wave=i)
                    for i,(k,j) in enumerate(jobs.items(),1)}
            self.assertEqual(generate(slots,routes)[0],jobs)
            for j in jobs.values():
                outputs.add(j["output"])
                self.assertEqual(Path(j["argv"][-1]).stem,r.MEASURED)
            x,y,*_=jobs
            for k in ("output","command","ordinal","wave"):
                with patch.dict(routes[y],{k:1 if k=="ordinal" else routes[x][k]}),self.assertRaises(ValueError):
                    generate(slots,routes)
            for k in ("input","arm","replay","controls"):
                with patch.dict(slots[x],{k:"other"}),self.assertRaises(ValueError):
                    generate(slots)
            with self.assertRaises(ValueError):
                generate(dict(reversed(slots.items())))
        self.assertEqual(len(outputs),8)

    def test_partitions(self):
        for reader,slot,texts,case,files in self.all:
            fees=dict(wholeFiles={k:2 for k in files},generatedBytes={},
                      generated={k:b.n.lex(t,".lean") for k,t in texts.items()},
                      translated={k:3 for k in case["native"]})
            bill=reader.prices(case,slot,texts,fees)
            self.assertEqual(sum(bill["withinApplication"].values()),fees["generated"][reader.MEASURED])
            self.assertEqual(bill["allTokens"],sum(fees["generated"].values())+2*len(files)+3*len(case["native"]))
            fees["generated"][reader.MEASURED]+=1
            with self.assertRaises(ValueError):
                reader.prices(case,slot,texts,fees)

    def test_records(self):
        for r,s,t,g,_ in self.all:
            data=logs(r,s,t,g)
            valid=r.reports(g,s,t,data)
            stated={root for lines in valid["declarations"].values() for root,_ in lines}
            self.assertTrue(stated>=set(law.flatten(r.controls(s))+law.flatten(r.endpoints(s))))
            module,=[k for k,v in data.items() if "[propext]" in v]
            for k,fake in ((module,data[module].replace("[propext]","[unapproved]")),
                           (module,data[module]+data[module]),(r.AUDIT,data[r.AUDIT]+"noise\n"),
                           (r.AUDIT,data[r.AUDIT].replace("forbidden dependency","not checked")),
                           (r.AUDIT,data[r.AUDIT].replace("same statement ","changed statement ")),
                           (r.AUDIT,data[r.AUDIT].replace(s["arm"],"other"))):
                with patch.dict(data,{k:fake}),self.assertRaises(ValueError):
                    r.reports(g,s,t,data)
            for name in law.flatten(r.controls(s)):
                with patch.dict(data,{module:data[module].replace(name,"other")}),self.assertRaises(ValueError):
                    r.reports(g,s,t,data)

    def test_operators(self):
        for site in o.assign.SITES:
            hand,api=[self.views[site,arm] for arm in o.assign.ARMS]
            if site=="count":
                self.assertIn("theorem laws ",hand[o.INPUT])
                self.assertNotIn("theorem laws ",api[o.INPUT])
                self.assertIn("ok.provider.generic ok",api[o.INPUT])
                self.assertIn("(TrialCount.laws ok).evaluate",hand[o.LINK])
                self.assertIn("ok.provider.evaluate",api[o.LINK])
                self.assertEqual(o.count(True)["dictionary"],o.count(False)["dictionary"])
            else:
                self.assertEqual(hand[o.INPUT].count("theorem projectedDictionary"),2)
                self.assertIn("((dictionary checked",api[o.INPUT])
                self.assertNotIn("projectedDictionary",api[o.INPUT])
                self.assertEqual(hand[o.LINK],api[o.LINK])
                self.assertIn("CoreLife.outgoing",api[o.CONTROL])
                self.assertIn("Selection.uint4.template.opRead",api[o.CONTROL])
            for text in (hand,api):
                self.assertIn("missingOrder",text[o.CONTROL])
                self.assertIn("wrongOverload",text[o.CONTROL])
                self.assertIn("compareType",text[o.AUDIT])
                self.assertIn("Operations.traverse",text[o.AUDIT])

    def test_mixed(self):
        manual,public=[self.views["combined",a] for a in m.assign.ARMS]
        self.assertEqual(manual[m.LINK],public[m.LINK])
        self.assertNotIn("structure Provider",manual[m.INPUT])
        self.assertIn("structure Provider",public[m.INPUT])
        for t in (manual,public):
            self.assertIn("Paired.untouched start zero",t[m.INPUT])
            self.assertIn("cover start 0",t[m.INPUT])
            self.assertIn("rejoin (remaining earlier) earlier.size",t[m.INPUT])
            self.assertIn("``Combined.Paired.rejoin",t[m.AUDIT])
            self.assertIn("``Combined.Paired.remaining",t[m.AUDIT])
            self.assertNotIn("Combined.verify",t[m.INPUT])
            self.assertIn("theorem sameWalk",t[m.OUT])
            self.assertNotIn("CombinedWitness",t[m.LINK])
            self.assertIn("Provider",t[m.AUDIT])
        explicit,public=[self.views["mixed-list",a] for a in m.assign.ARMS]
        self.assertIn("fail_if_success cpp_automatic_start",public[m.OUT])
        self.assertIn("cpp_client",public[m.INPUT])
        self.assertNotIn("cpp_client",explicit[m.INPUT])
        self.assertEqual(explicit[m.INPUT].count("Table.Introduction.liftWith"),3)
        self.assertIn("Table.Operation.liftWith",explicit[m.INPUT])
        for t in (explicit,public):
            self.assertNotIn("MixedLink",t[m.INPUT])
            self.assertNotIn("MixedWitness",t[m.LINK])
            self.assertIn("MixedLink.owner",t[m.AUDIT])
            self.assertIn("Together.destroy",t[m.AUDIT])
            self.assertIn("MixedTable.disjoint",t[m.AUDIT])
            self.assertIn("forbid env",t[m.AUDIT])

    def test_exclusion(self):
        for r,slot,texts,case,_ in self.all:
            old=deepcopy(case)
            injected={"count":"CountReached","search":"SeekControls","combined":"CombinedWitness",
                      "mixed-list":"MixedLink"}[slot["case"]]
            old["graph"][r.MEASURED]["imports"].append(injected)
            with self.assertRaises(ValueError):
                r.boundary(old,slot["case"],slot["arm"])

    def test_pins(self):
        for reader,path in ((m.assign,m.CLIENT+"CombinedOpen.lean"),(m.assign,m.VIEW+"MixedList.lean"),
                            (o.assign,o.SOURCES["Raw"]),(o.assign,o.a.OPS)):
            with patch.dict(reader.PINS,{path:"0"*64}),self.assertRaises(ValueError):
                reader.sources(list(reader.base_slots(MATRIX).values()))


if __name__=="__main__":
    unittest.main()
