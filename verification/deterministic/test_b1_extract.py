"""Static projections on public bytes with invented observations and commands."""
from copy import deepcopy
import json
from pathlib import Path
import re
import sys
import unittest


def deny(event,args):
    if event.startswith(("subprocess.","socket.")) or event in (
            "os.exec","os.fork","os.posix_spawn","os.system","os.spawn"):
        raise AssertionError(event)


sys.addaudithook(deny)
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE),"verification/deterministic"]
import b1_extract as x
import b1_structural as st
from b1_extract import p,m,NS,NEG,CONTROL,INPUT,AUDIT


BOOK = json.loads(Path("verification/deterministic/matrix/plan.json").read_bytes())
SYS = dict(roots=["/example/lib"],tools={k:dict(path="/example/bin/"+k)
           for k in ("lean","checker","lake","clang","importer")})
REV = dict(commit="0"*40)
RUNNERS = (x.assign,st.assign)


def projects():
    for a in RUNNERS:
        deps = a.support()
        for s in a.base_slots(BOOK).values():
            yield a,s,*a.recipe(HERE,s,deps)


def dump(obj):
    return json.dumps(obj,sort_keys=True,separators=(",",":"),ensure_ascii=False)+"\n"


def law(site):
    borrow = site=="borrow"
    return dict(theorem=x.focus(site),type="synthetic",direction="forward",cost=1,
                rigid=[],recover=list(range(6 if borrow else 3)),conditions=[6] if borrow else [])


def trace(site):
    root = m.occurrence(NS+"extract")
    hit = dict(origin=root+"0.1.1",path=[1,1])
    return dict(root=root,version=1,tried=2,total=2,limit=256,backtrack=True,skipped=[],
                recipe=dict(extract=x.TAKE+"focus",input=hit,constants=[x.focus(site)]),
                remaining="restoration and caller frame")


def fake(a,s,texts,case):
    logs = dict.fromkeys(case["order"],"")
    site,arm = s["case"],s["arm"]
    if a is x.assign:
        first = law(site)
        if arm=="registered":
            logs[INPUT] = dump([first])+dump(trace(site))
        logs[CONTROL] = dump([first,dict(first,theorem=NEG+"indirect")])
    for mod,ns in [(INPUT,NS),(CONTROL,NEG)]:
        for name in re.findall(r"^#print axioms (\S+)$",texts[mod],re.M):
            logs[mod] += "'"+ns+name+"' depends on axioms: [propext]\n"
    logs[AUDIT] = "".join(f"{n} uses {k} 1 times\n" for n,k in x.syntactic(site,arm))
    logs[AUDIT] += "".join(mark+"\n" for mark in a.marks(s))
    logs[AUDIT] += f"checked {s['row']} {site} {arm}\n"
    return logs


def raw_costs(files,texts):
    return dict(wholeFiles={f:8 for f in files},generatedBytes={},
                generated={k:p.n.lex(t,".lean") for k,t in texts.items()},translated={})


class Cases(unittest.TestCase):
    def test_jobs(self):
        outputs=set()
        for a in RUNNERS:
            base=a.base_slots(BOOK)
            self.assertEqual(len(base),4)
            jobs,missing=a.proposals(HERE,REV,base,None,BOOK,SYS)
            self.assertEqual(missing,{})
            routes={k:dict(wave=i,ordinal=0,output=j["output"],command=p.key(j))
                    for i,(k,j) in enumerate(jobs.items(),1)}
            self.assertEqual(a.proposals(HERE,REV,base,routes,BOOK,SYS)[0],jobs)
            k=next(iter(jobs))
            for edit in [dict(wave=2),dict(command="a"*64),dict(output="bad")]:
                wrong = deepcopy(routes)
                wrong[k].update(edit)
                with self.assertRaises(ValueError):
                    a.proposals(HERE,REV,base,wrong,BOOK,SYS)
            for edit in [dict(arm="different"),dict(replay=[]),dict(controls=[])]:
                with self.assertRaises(ValueError):
                    a.proposals(HERE,REV,{**base,k:dict(base[k],**edit)},None,BOOK,SYS)
            jobs2,unbound=a.proposals(HERE,REV,{**base,"extra":dict(base[k],protocol="paired")},None,BOOK,SYS)
            self.assertEqual(jobs2,jobs)
            self.assertEqual(list(unbound),["extra"])
            outputs.update(j["output"] for j in jobs.values())
        self.assertEqual(len(outputs),8)

    def test_cuts(self):
        shared={}
        for a,s,t,c,files in projects():
            site,arm=s["case"],s["arm"]
            self.assertEqual(c["native"],{})
            active=p.n.phases.closure(c["graph"],INPUT)
            self.assertEqual(active.intersection(t),{INPUT})
            self.assertEqual(x.FW+"SeparationPlan" in active,arm=="checker")
            self.assertNotIn("Theseus.Applications.Spatial",c["graph"])
            self.assertIn(x.SITES,files)
            self.assertIn(x.METER,files)
            self.assertIn(a.SELF,files)
            self.assertIn("b1_match.py",[Path(f).name for f in files])
            self.assertEqual(list(t),[INPUT,CONTROL,AUDIT])
            self.assertEqual(t[INPUT].count("cpp_reserve"),int(arm=="registered"))
            self.assertEqual(t[INPUT].count("cpp_take_checked"),int(arm=="checker"))
            self.assertEqual(t[INPUT].count("Take.right A (Take.last F"),int(arm in ("combinators","direct")))
            self.assertIn("apply ResourceLaw.applyStore rhs lhs (extract",t[INPUT])
            self.assertIn("Take.restore",t[INPUT])
            self.assertIn("Rule γ p (.live (.eval",t[INPUT])
            self.assertIn("Logic.Indexed.Rule.frame",t[AUDIT])
            self.assertIn("Logic.Indexed.Expression.assign",t[AUDIT])
            if a is st.assign:
                self.assertEqual("def single := freeze takeOne [2]" in t[INPUT],arm=="checker")
                self.assertIn("oneLinks A F (Indexed.integer γ a (g+1) x)",t[CONTROL])
                self.assertIn(x.NS+"route,[1,1]",t[INPUT]+t[CONTROL])
                self.assertIn("h.frame.exactly",t[CONTROL])
            else:
                self.assertIn("opaque forwarded",t[CONTROL])
                self.assertIn("Meta.isDefEq",t[AUDIT])
                self.assertIn("Take.openFixed",t[CONTROL])
            chunk=a.pieces(s)[0]
            cut=(m.sig(chunk["take"],"extract"),chunk["operation"],chunk["restoration"],chunk["indexed"])
            self.assertEqual(shared.setdefault(site,cut),cut)
            self.assertEqual(list(a.endpoints(s)),s["replay"])
            self.assertEqual(list(a.controls(s)),s["controls"])
            ctx=dict(case=c,system=SYS,limits=a.LIMITS)
            jobs=list(a.steps(HERE,ctx))
            self.assertEqual([j["name"] for j in jobs].count("compile-"+INPUT),1)
            self.assertEqual(jobs[-1]["name"],"fresh-input")
            raw=raw_costs(files,t)
            prices=a.prices(c,s,t,raw)
            self.assertEqual(sum(prices["withinApplication"].values()),raw["generated"][INPUT])
            self.assertEqual(prices["allTokens"],8*len(files)+sum(raw["generated"].values()))
            raw["generated"][INPUT]-=1
            with self.assertRaises(ValueError):
                a.prices(c,s,t,raw)

    def test_reports(self):
        for a,s,t,c,_ in projects():
            site,arm=s["case"],s["arm"]
            logs=fake(a,s,t,c)
            result=a.reports(c,s,t,logs)
            self.assertTrue(result["application"] and result["controls"])
            wrongs=[(AUDIT,""),(AUDIT,logs[AUDIT].replace("1 times","0 times",1)),
                    (AUDIT,logs[AUDIT].replace(a.marks(s)[0]+"\n","")),
                    (CONTROL,""),(CONTROL,logs[CONTROL].replace("propext","SplitInput._native.decide.ax")),
                    (INPUT,logs[INPUT].replace("propext","SplitInput._native.decide.ax")),
                    (INPUT,logs[INPUT]+dump([law(site)]))]
            if a is x.assign:
                self.assertEqual(len(result["inventory"]),int(arm=="registered"))
                self.assertEqual(len(result["refused"]),2)
                for label in ["absent","wrong","reverse"]:
                    table=list(result["refused"])
                    if label=="absent":
                        table.pop()
                    elif label=="wrong":
                        table[1]=dict(table[1],theorem="dummy")
                    else:
                        table.reverse()
                    wrongs.append((CONTROL,dump(table)+logs[CONTROL].split("\n",1)[1]))
                if arm=="registered":
                    row=trace(site)
                    row["recipe"]["input"]["origin"]=row["root"]+"0.0"
                    wrongs.append((INPUT,logs[INPUT].replace(dump(trace(site)),dump(row))))
                    wrongs.append((INPUT,logs[INPUT].replace(dump([law(site)]),dump(result["refused"]))))
                    wrongs.append((INPUT,logs[INPUT].replace(dump(trace(site)),"")))
            else:
                self.assertEqual(result["steps"],[2] if arm=="checker" else None)
            for mod,data in wrongs:
                with self.subTest(slot=s["slot"],module=mod), self.assertRaises(ValueError):
                    a.reports(c,s,t,{**logs,mod:data})

    def test_import_isolation(self):
        for a in RUNNERS:
            deps=a.support()
            deps[0][x.FW+"SpatialPlan"]["imports"].append("tests.framework.plan.ExtractionSites")
            with self.assertRaises(ValueError):
                a.recipe(HERE,next(iter(a.base_slots(BOOK).values())),deps)


if __name__ == "__main__":
    unittest.main()
