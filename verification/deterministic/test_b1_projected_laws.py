"""Process-free recipe and receipt mutations. All diagnostics are synthetic."""
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch
import json
import re
import sys
import unittest


def deny(event, _):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(deny)
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_projected_laws as common
import b1_algorithm as a
import b1_record_loop as r

b=common.b
FAKE=dict(roots=["/synthetic/lib"],tools={k:dict(path="/synthetic/bin/"+k)
          for k in ("lean","checker","importer","lake","clang")})


def reports(reader,slot,texts,case):
    out={m:"" for m in case["order"]}
    for m,src in texts.items():
        out[m]="".join(f"'{name}' depends on axioms: [propext]\n" for name in
                       re.findall(r"^#print axioms (\S+)$",src,re.M))
    args=slot["case"],slot["arm"]
    checks,types,_=reader.evidence(*args)
    out[reader.AUDIT]="\n".join(common.expectations(*args,checks,types))+"\n"
    return out


class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix=json.loads((b.ROOT/b.BASE/"matrix/plan.json").read_text())
        cls.slots={}
        cls.deps={}
        cls.views={}
        for reader in (a.assign,r.assign):
            cls.slots[reader]=reader.base_slots(cls.matrix)
            cls.deps[reader]=reader.support()
            for slot in cls.slots[reader].values():
                cls.views[slot["case"],slot["arm"]]=reader.recipe(HERE,slot,cls.deps[reader])

    def test_commands(self):
        outputs=set()
        for part,slots in self.slots.items():
            def proposed(rows,routes=None):
                return part.proposals(HERE,dict(commit="a"*40),rows,routes,self.matrix,FAKE)
            jobs,missing=proposed(slots)
            self.assertFalse(missing)
            self.assertEqual(len(jobs),6)
            routes={k:dict(command=b.key(j),ordinal=0,output=j["output"],wave=i)
                    for i,(k,j) in enumerate(jobs.items(),1)}
            self.assertEqual(proposed(slots,routes)[0],jobs)
            x,y,*_=jobs
            for fld in ["wave","output","ordinal","command"]:
                drift=deepcopy(routes)
                drift[y][fld]=1 if fld=="ordinal" else routes[x][fld]
                with self.assertRaises(ValueError):
                    proposed(slots,drift)
            for field in ("case","arm","controls","replay"):
                bad=deepcopy(slots)
                bad[y][field]=None
                with self.assertRaises(ValueError):
                    proposed(bad)
            with self.assertRaises(ValueError):
                proposed(dict(reversed(slots.items())))
            for key,slot in slots.items():
                job=jobs[key]
                outputs.add(job["output"])
                folder=HERE/job["output"]
                texts,case,files=part.recipe(folder,slot,self.deps[part])
                self.assertIn(common.SELF,files)
                steps=list(part.steps(folder,dict(case=case,limits=part.LIMITS,system=FAKE)))
                by={s["name"]:s["argv"] for s in steps}
                self.assertEqual(len(steps),len(by))
                self.assertEqual(by["compile-"+part.MEASURED],job["argv"])
                self.assertEqual(by["replay"][2:],case["order"])
                self.assertEqual(by["fresh"][1:],["--fresh","-v",part.AUDIT])
                self.assertEqual(by["fresh-input"][1:],["--fresh","-v",part.MEASURED])
                self.assertEqual("write-A" in by,slot["case"]=="count")
                if "write-A" in by:
                    self.assertEqual(by["write-A"],by["read-A"]+["--write"])
                    self.assertIn("--declarations",by["write-A"])
        self.assertEqual(len(outputs),12)

    def test_prices(self):
        for reader,slots in self.slots.items():
            for s in slots.values():
                texts,case,paths=self.views[s["case"],s["arm"]]
                raw=dict(wholeFiles={p:2 for p in paths},generatedBytes={},
                         generated={m:b.n.lex(t,".lean") for m,t in texts.items()},
                         translated={k:3 for k in case["native"]})
                bill=reader.prices(case,s,texts,raw)
                self.assertEqual(sum(bill["withinApplication"].values()),raw["generated"][reader.MEASURED])
                self.assertEqual(bill["allTokens"],2*len(paths)+sum(raw["generated"].values())+3*len(case["native"]))
                raw["generated"][reader.MEASURED]+=1
                with self.assertRaises(ValueError):
                    reader.prices(case,s,texts,raw)

    def test_pins(self):
        for reader,slots in self.slots.items():
            allfiles=reader.sources(list(slots.values()))
            self.assertEqual(sorted({p for s in slots.values()
                                      for p in self.views[s["case"],s["arm"]][2]}),allfiles)
            self.assertFalse(set(reader.PINS)-set(allfiles))
            for f in ("examples/library/search.hpp","tests/framework/KernelDeps.lean"):
                with patch.dict(reader.PINS,{f:"0"*64}),self.assertRaises(ValueError):
                    reader.sources(list(slots.values()))
            with patch.dict(reader.PINS,{a.OPS if reader is a.assign else r.ENGINE:"0"*64}),self.assertRaises(ValueError):
                reader.sources(list(slots.values()))

    def test_mutations(self):
        for reader,slots in self.slots.items():
            for s in slots.values():
                site,arm=s["case"],s["arm"]
                texts,case,_=self.views[site,arm]
                fake=reports(reader,s,texts,case)
                out=reader.reports(case,s,texts,fake)
                asserted={pair[0] for roots in out["declarations"].values() for pair in roots}
                self.assertEqual(asserted,set(common.flatten(reader.controls(s))+common.flatten(reader.endpoints(s))))
                for spec in (reader.controls(s),reader.endpoints(s)):
                    for name in common.flatten(spec):
                        bad=fake.copy()
                        proof,=[m for m,src in fake.items() if "'"+name+"'" in src]
                        bad[proof]=fake[proof].replace("'"+name+"'","'replaced'")
                        with self.assertRaises(ValueError):
                            reader.reports(case,s,texts,bad)
                mod=next(m for m,t in fake.items() if "[propext]" in t)
                for name,new in [(mod,fake[mod].replace("[propext]","[unapproved]")),
                                 (mod,fake[mod]+fake[mod]),
                                 (reader.AUDIT,""),
                                 (reader.AUDIT,f"proof occurrence x in {reader.MEASURED} also resolves in Known\n"+fake[reader.AUDIT]),
                                 (reader.AUDIT,"proof occurrence x in Unknown also resolves in Known\n"+fake[reader.AUDIT])]:
                    with self.assertRaises(ValueError):
                        reader.reports(case,s,texts,dict(fake,**{name:new}))
                with self.assertRaises(ValueError):
                    reader.reports(case,s,texts,dict(reversed(fake.items())))
                wrong=({"search":"SeekControls","count":"CountControls"}[site] if reader is a.assign
                       else ("tests.framework.partial.Controls" if site=="partial" else common.PARTS))
                rejected=deepcopy(case)
                rejected["graph"][reader.MEASURED]["imports"].append(wrong)
                with self.assertRaises(ValueError):
                    reader.boundary(rejected,site,arm)

    def test_independent_endpoints(self):
        for reader,slots in self.slots.items():
            for site in reader.SITES:
                variants=[]
                for arm in reader.ARMS:
                    texts,case,_=self.views[site,arm]
                    checks,types,_=reader.evidence(site,arm)
                    variants.append((types,texts[reader.MEASURED]))
                    by={k:(set(no),set(yes)) for k,no,yes in checks}
                    for x,y in types:
                        self.assertIn("compareType ``"+x+" ``"+y,texts[reader.AUDIT])
                    if site=="search":
                        no,yes=by[a.S+"operation"]
                        self.assertIn(a.CHECKED+"contract",no)
                        self.assertEqual(a.SEEK+"genericAt" in yes,arm!=a.DIRECT)
                        self.assertEqual(a.CHECKED+"recover" in yes,arm==a.SCHEMA)
                    elif site=="count":
                        no,yes=by[a.STACK+"currentReached"]
                        self.assertIn(a.STACK+"reached",no)
                        self.assertIn(a.SITE+"currentEvaluate",yes)
                        self.assertIn(a.STACK+"currentFourthCall",yes)
                        self.assertIn(a.STACK+"retireAll",yes)
                        self.assertIn(a.C+"operation",by[a.SITE+"currentRule"][1])
                        self.assertEqual(a.C+"laws" in by[a.C+"operation"][1],arm==a.MANUAL)
                        self.assertEqual(a.CALLS+"decision" in by[a.C+"operation"][1],arm==a.SCHEMA)
                    else:
                        _,ns,prior,*_=r.scope(site)
                        no,yes=by[ns+"recordOperation"]
                        self.assertIn(prior,no)
                        self.assertIn(r.J+"Laws.recordRule",yes)
                        self.assertEqual(r.D+".Fact.ownership" in yes,arm==r.SHARED)
                        self.assertEqual(r.D in no,arm==r.DIRECT)
                self.assertTrue(all(x[0]==variants[0][0] for x in variants))
                self.assertEqual(len(set(x[1] for x in variants)),len(reader.ARMS))


if __name__=="__main__":
    unittest.main()
