"""Static routing, proof separation, synthetic diagnostic and source-cost tests."""
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch
import json
import re
import sys
import unittest


def deny(event,_):
    if event.startswith(("subprocess.","os.system","os.fork","os.exec","os.spawn","os.posix_spawn","socket.")):
        raise AssertionError(event)


sys.addaudithook(deny)
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(Path.cwd()/"verification/deterministic")]
import b1_projected_laws as common
import b1_potential as p
import b1_refine as r

b=common.b
SYSTEM=dict(roots=["/synthetic/lib"],tools={n:dict(path="/synthetic/bin/"+n)
            for n in ("lean","importer","checker","lake","clang")})


def synthetic(reader,slot,texts,case):
    logs={m:"" for m in case["order"]}
    for m,t in texts.items():
        logs[m]="".join(f"'{n}' depends on axioms: [propext]\n" for n in
                        re.findall(r"^#print axioms (\S+)$",t,re.M))
    args=slot["case"],slot["arm"]
    checks,types,_=reader.evidence(*args)
    logs[reader.AUDIT]="\n".join(common.expectations(*args,checks,types))+"\n"
    return logs


def statement(src,name):
    sep=":= by" if name=="accounting" else ":="
    return " ".join(src.split("theorem "+name+" ",1)[1].split(sep,1)[0].split())


class ValueRows(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix=json.loads((b.ROOT/b.BASE/"matrix/plan.json").read_text())
        cls.slots={}
        cls.views={}
        for reader in (r.assign,p.assign):
            slots=reader.base_slots(cls.matrix)
            cls.slots[reader]=slots
            deps=reader.support()
            for s in slots.values():
                cls.views[s["case"],s["arm"]]=reader.recipe(HERE,s,deps)

    def test_routing(self):
        outputs=set()
        for reader,slots in self.slots.items():
            def jobs(group,routes=None):
                return reader.proposals(HERE,dict(commit="a"*40),group,routes,self.matrix,SYSTEM)
            table,missing=jobs(slots)
            self.assertFalse(missing)
            self.assertEqual(len(table),4 if reader is r.assign else 2)
            routes={k:dict(command=b.key(j),ordinal=0,output=j["output"],wave=i)
                    for i,(k,j) in enumerate(table.items(),1)}
            self.assertEqual(jobs(slots,routes)[0],table)
            x,y,*_=slots
            for field in ("wave","output","command","ordinal"):
                changed=deepcopy(routes)
                changed[y][field]=1 if field=="ordinal" else routes[x][field]
                with self.assertRaises(ValueError):
                    jobs(slots,changed)
            for field in ("arm","case","controls","replay"):
                changed=deepcopy(slots)
                changed[y][field]=None
                with self.assertRaises(ValueError):
                    jobs(changed)
            with self.assertRaises(ValueError):
                jobs(dict(reversed(slots.items())))
            for k,slot in slots.items():
                outputs.add(table[k]["output"])
                _,case,_=self.views[slot["case"],slot["arm"]]
                self.assertEqual(case["native"],{})
                stages=reader.steps(HERE,dict(case=case,system=SYSTEM,limits=reader.LIMITS))
                argv={s["name"]:s["argv"] for s in stages}
                self.assertEqual(argv["replay"][2:],case["order"])
                self.assertEqual(argv["fresh"][1:],["--fresh","-v",reader.AUDIT])
                self.assertEqual(argv["fresh-input"][1:],["--fresh","-v",reader.MEASURED])
        self.assertEqual(len(outputs),6)

    def test_refine(self):
        for site,ops in (("queue",["popRule","cleanupRule","reclaim"]),
                        ("unique",["writeBack","getClosed","selfRule","transferRule","observe"])):
            left,I,_=self.views[site,r.DIRECT]
            right,D,_=self.views[site,r.LAW]
            a,c=left[r.INPUT],right[r.INPUT]
            self.assertNotIn(r.F,I["graph"])
            self.assertIn(r.F,D["graph"])
            self.assertIn(".consequence",a)
            for token in [".synthesize",".escape","Operation.Synthesis"]:
                self.assertNotIn(token,a)
                self.assertIn(token,c)
            for root in ops+["install","linked","first","second"]:
                self.assertEqual(statement(a,root),statement(c,root),root)
            for label in ("unclosed","sameBuffer" if site=="queue" else "noSecondOwner"):
                for group in (left,right):
                    self.assertIn("theorem "+label,group[r.NEG])
                    self.assertNotIn("theorem "+label,group[r.INPUT])
            self.assertIn("noSynthesis",right[r.NEG])
            self.assertNotIn("noSynthesis",left[r.NEG])

    def test_potential(self):
        left,_,_=self.views["growth",p.MANUAL]
        right,_,_=self.views["growth",p.SEARCH]
        for m in (p.INPUT,p.BOUNDS,p.NEG):
            self.assertNotRegex(re.sub(r"/-!.*?-/", "", left[m], flags=re.S),
                                r"\b(search|enumerated|automatic|selected)\b")
            self.assertNotRegex(right[m],r"\bmanual\b")
        a,c=left[p.INPUT],right[p.INPUT]
        self.assertIn("search 8 acceptable",c)
        self.assertIn("def derived : Coeff := (3,2)",a)
        for root in [*p.METERED,"client","sequence","accounting"]:
            self.assertEqual(statement(a,root),statement(c,root),root)
        for group in (left,right):
            for impl,measure in p.METERED.values():
                self.assertIn("attach ("+impl+" linked",group[p.INPUT])
                self.assertIn(measure,group[p.INPUT])
            for root in ("clipped","underpaid","spliced"):
                self.assertIn("theorem "+root,group[p.NEG])
                self.assertNotIn("theorem "+root,group[p.INPUT])

    def test_review(self):
        for reader,slots in self.slots.items():
            for s in slots.values():
                texts,case,_=self.views[s["case"],s["arm"]]
                logs=synthetic(reader,s,texts,case)
                reports=reader.reports(case,s,texts,logs)
                for root,banned,needed in reports["dependencies"]:
                    self.assertIn("checkPass env [``"+root+"]",texts[reader.AUDIT])
                    self.assertFalse(set(banned)&set(needed))
                expected=set(common.flatten(reader.controls(s)))
                self.assertTrue(expected.issubset(
                    {n for group in reports["declarations"].values() for n,_ in group}))
                for key in texts:
                    for bad in ("",logs[key]+logs[key],logs[key]+"extra\n"):
                        with self.assertRaises(ValueError):
                            reader.reports(case,s,texts,{**logs,key:bad})
                m=reader.MEASURED
                for bad in (logs[m].replace("propext","bad"),logs[m].replace("propext","propext, propext"),
                            logs[m].replace("depends","ignored",1)):
                    with self.assertRaises(ValueError):
                        reader.reports(case,s,texts,{**logs,m:bad})
                wrong=dict(reversed(logs.items()))
                with self.assertRaises(ValueError):
                    reader.reports(case,s,texts,wrong)

    def test_coverage(self):
        for reader,slots in self.slots.items():
            union=reader.sources(list(slots.values()))
            self.assertFalse(set(reader.PINS)-set(union))
            self.assertEqual(union,sorted({p for s in slots.values()
                               for p in self.views[s["case"],s["arm"]][2]}))
            for path in ("tests/framework/KernelDeps.lean",next(iter(reader.PINS)),
                         next(path for path in reader.PINS if path.endswith(".cpp"))):
                with patch.dict(reader.PINS,{path:"0"*64}),self.assertRaises(ValueError):
                    reader.sources(list(slots.values()))
            for s in slots.values():
                texts,case,files=self.views[s["case"],s["arm"]]
                raw=dict(wholeFiles={path:2 for path in files},translated={},generatedBytes={},
                         generated={m:b.n.lex(t,".lean") for m,t in texts.items()})
                bill=reader.prices(case,s,texts,raw)
                self.assertEqual(bill["allTokens"],2*len(files)+sum(raw["generated"].values()))
                self.assertEqual(sum(bill["withinApplication"].values()),raw["generated"][reader.MEASURED])
                raw["generated"][reader.MEASURED]+=1
                with self.assertRaises(ValueError):
                    reader.prices(case,s,texts,raw)


if __name__=="__main__":
    unittest.main()
