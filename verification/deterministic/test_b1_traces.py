"""Inspect only literal projections and in-memory observations. Prohibit all children."""
from copy import deepcopy
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch


def forbid(event, _):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(forbid)
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_projection as p
import b1_traces as t
import b1_saturate as g
import b1_prefix as h
import b1_protected as l

FAKE=dict(roots=["/fake/lib"],tools={tool:dict(path="/fake/bin/"+tool)
          for tool in "lean checker lake clang importer".split()})
RUNNERS=[g.runner,h.runner,l.runner]


def synthetic(r,s,texts):
    lines=[f"'{root}' depends on axioms: [propext]" for root in r.roots(s)]
    lines.append("matched "+r.target(s))
    lines.extend("projected "+m+" declarations=8 imports=2 bodies=5 occurrences=61" for m in list(texts)[:-1])
    lines.append("checked "+" ".join(s[k] for k in ("row","case","arm")))
    return "\n".join(lines)


class TestTraces(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix=p.cov.policies()[1]
        cls.slots={r:r.base_slots(cls.matrix) for r in RUNNERS}
        cls.data={}
        for r in RUNNERS:
            deps=r.support()
            for key,s in cls.slots[r].items():
                cls.data[key]=r.recipe(HERE,s,deps)

    def proposals(self,r,slots,routes=None):
        return r.proposals(HERE,dict(commit="3"*40),slots,routes,self.matrix,FAKE)

    def test_order(self):
        seen=set()
        for r,slots in self.slots.items():
            self.assertEqual(len(slots),4)
            self.assertEqual(r.INPUT_MODE,"annotated" if r is h.runner else "domain-assisted")
            jobs,missing=self.proposals(r,slots)
            self.assertEqual(missing,{})
            self.assertEqual(list(slots),list(jobs))
            routes={k:dict(command=p.key(job),ordinal=0,wave=i,output=job["output"])
                    for i,(k,job) in enumerate(jobs.items(),1)}
            self.assertEqual(self.proposals(r,slots,routes)[0],jobs)
            for key,job in jobs.items():
                seen.add(job["output"])
                s=slots[key]
                self.assertEqual(job["keys"],[key])
                self.assertEqual(job["lane"],"serial")
                self.assertIn(r.MEASURED+".lean",job["argv"][-1])
                self.assertEqual(list(r.controls(s)),s["controls"])
                self.assertEqual(list(r.endpoints(s)),s["replay"])
            k,u=list(slots)[:2]
            for field in ["wave","ordinal","command","output"]:
                bad=deepcopy(routes)
                bad[u][field]=1 if field=="ordinal" else bad[k][field]
                with self.assertRaises(ValueError):
                    self.proposals(r,slots,bad)
            for f in ("input","cohort","trial","policy","order","lane","case","arm","controls","replay"):
                bad=deepcopy(slots)
                bad[k][f]=[]
                with self.assertRaises(ValueError):
                    self.proposals(r,bad)
            with self.assertRaises(ValueError):
                self.proposals(r,dict(reversed(list(slots.items()))))
            with self.assertRaises(ValueError):
                r.sources(list(slots.values())[:-1])
            altered=dict(slots,other=dict(slots[k],protocol="paired"))
            self.assertIn("other",self.proposals(r,altered)[1])
            with patch.dict(r.PINS,{next(iter(r.PINS)):"7"*64}),self.assertRaises(ValueError):
                r.support()
        self.assertEqual(len(seen),12)

    def test_graph(self):
        for r,slots in self.slots.items():
            for key,s in slots.items():
                texts,case,files=self.data[key]
                self.assertTrue({*r.PINS,r.SELF,t.SELF,p.SELF}<=set(files))
                self.assertEqual(len(t.origins(case)),6)
                self.assertIn("examples/library/queue.hpp",files)
                self.assertEqual([m for m in case["order"] if m in texts],list(texts))
                self.assertEqual(list(texts)[-1],r.AUDIT)
                self.assertNotRegex("\n".join(texts.values()),r"\b(sorry|native_decide|unsafe|admit)\b")
                audit=texts[r.AUDIT]
                self.assertIn("Meta.isDefEq",audit)
                self.assertIn("checkPass env",audit)
                self.assertIn("occurrences body",audit)
                self.assertEqual(re.findall(r"^#print axioms (\S+)",audit,re.M),r.roots(s))
                for labels in r.controls(s).values():
                    for label in labels:
                        self.assertIn(label,audit)
                allowed=p.links.restrict(r.MEASURED,case["graph"],case["native"])
                poison=deepcopy(allowed)
                extra={g.runner:g.GRAPH,h.runner:"ProtocolWitness",l.runner:"ProtocolLink"}[r]
                poison["graph"][extra]={}
                with self.assertRaises(ValueError):
                    r.scope(s,case,poison)
                with patch.dict(t.ORIGINS,{"Theseus.Library.Queue.Library":["different.hpp"]}), \
                        self.assertRaises((ValueError,FileNotFoundError)):
                    t.origins(case)

    def test_reports(self):
        for r,slots in self.slots.items():
            for key,s in slots.items():
                txt,case,_=self.data[key]
                def read(synthetic_log):
                    return r.reports(case,s,txt,{r.AUDIT:synthetic_log})
                ok=synthetic(r,s,txt)
                review=read(ok)
                self.assertIn(r.MEASURED,review["positive"])
                self.assertIn(r.AUDIT,review["downstream"])
                for line in ok.splitlines():
                    with self.assertRaises(ValueError):
                        read(ok.replace(line,""))
                with self.assertRaises(ValueError):
                    r.reports(case,s,txt,{r.AUDIT:ok, r.MEASURED:"extra"})
                for bad in [ok+"\nextra",ok+"\n"+ok,ok.replace("propext","sorryAx"),
                            ok.replace("matched ","matched unrelated."),
                            ok.replace("bodies=5","bodies=9"),
                            ok.replace("occurrences=61","occurrences=3"),
                            ok.replace("checked ","checked different ")]:
                    with self.assertRaises(ValueError):
                        read(bad)

    def test_prices(self):
        for r,slots in self.slots.items():
            jobs,_=self.proposals(r,slots)
            for key,s in slots.items():
                job=jobs[key]
                txt,case,files=self.data[key]
                raw=dict(wholeFiles={k:3 for k in files},generated={k:p.n.lex(v,".lean") for k,v in txt.items()},
                         translated={},generatedBytes=41)
                bill=r.prices(case,s,txt,raw)
                self.assertEqual(bill["allTokens"],sum(bill["tokens"].values()))
                self.assertEqual(list(bill["matrixViews"]),r.CHARGES)
                self.assertEqual(bill["throughInput"][-1],r.MEASURED)
                self.assertEqual(bill["tokens"]["nativeSource"],18)
                raw["generated"][r.MEASURED]-=1
                with self.assertRaises(ValueError):
                    r.prices(case,s,txt,raw)
                case=deepcopy(case)
                for m in txt:
                    case["graph"][m].update(base=str(HERE/job["output"]),path=str(HERE/job["output"]/(m+".lean")))
                steps=list(r.steps(HERE/job["output"],dict(case=case,system=FAKE,limits=r.LIMITS)))
                anchor,=[q for q in steps if q["name"]=="compile-"+r.MEASURED]
                self.assertEqual((anchor["argv"],anchor["env"]),(job["argv"],job["env"]))
                events=[(q["name"],dict(startNs=2*i+1,endNs=2*i+2,userUs=1,systemUs=1,peakKiB=1))
                        for i,q in enumerate(steps)]
                self.assertEqual(r.summarize(case,events,1,len(events)*2)["stages"]["replay"]["commands"],3)
                for omit in ("compile-"+r.MEASURED,"compile-"+r.AUDIT,"fresh-input"):
                    with self.assertRaises(ValueError):
                        r.summarize(case,[q for q in events if q[0]!=omit],1,len(events)*2)

    def test_islands(self):
        claims={}
        for key,s in self.slots[g.runner].items():
            texts,case,_=self.data[key]
            site=s["case"]
            replay=g.compiled(s)
            self.assertEqual("Proof.replay" in texts[g.INPUT],replay)
            self.assertEqual("Graph.propose" in texts.get(g.GRAPH,""),replay)
            self.assertIn("cycle.run .offset",texts[g.REJECT])
            self.assertIn("cycle = false",texts[g.REJECT])
            self.assertEqual(g.operation(s).split(" :=\n")[0],g.operation(s,True).split(" :=\n")[0])
            goal=texts[g.AUDIT].split("private def expected : Prop := ")[1].split("\n\n")[0]
            self.assertEqual(claims.setdefault(site,goal),goal)
            seen=g.runner.evidence(s,texts)
            if replay:
                self.assertEqual(seen["graph"]["nodes"],15 if site=="queue" else 13)
                self.assertIn("Proof.replay",texts[g.AUDIT])
                self.assertIn("Graph.Graph.sound",texts[g.AUDIT])
                altered=deepcopy(texts)
                altered[g.GRAPH]=altered[g.GRAPH].replace("Graph.propose","Graph.other")
                with self.assertRaises(ValueError):
                    g.runner.evidence(s,altered)
            else:
                self.assertIsNone(seen["graph"])
            self.assertNotIn("tests.framework.pure.SaturateReplay",case["graph"])

    def test_prefix(self):
        claims={}
        for key,s in self.slots[h.runner].items():
            texts,case,_=self.data[key]
            proof,link=texts[h.INPUT],texts[h.LINK]
            expected=6 if h.cell(s) else 12
            data=h.runner.evidence(s,texts)
            self.assertEqual(data["manualIdentitySteps"],expected if h.explicit(s) else 0)
            self.assertEqual(data["inferredIdentitySteps"],0 if h.explicit(s) else expected)
            self.assertEqual("namespace Explicit" in proof,h.explicit(s))
            self.assertEqual("namespace Inferred" in proof,not h.explicit(s))
            self.assertEqual("rejectLostCommit" in link,not h.cell(s))
            self.assertEqual("failedAtCut "+h.linked(s) in link,not h.cell(s))
            if not h.cell(s):
                self.assertIn("[``failedAtCut] (witnesses.take 4",texts[h.AUDIT])
                self.assertIn("[``checkedFailure] (against",texts[h.AUDIT])
            self.assertIn("Paths.appendOnly",link)
            self.assertIn(h.selected(s),link)
            self.assertNotIn("ProtocolPrefixCompare",case["graph"])
            goal=link.split("def Linked ")[1].split("\ntheorem "+h.linked(s))[0]
            self.assertEqual(claims.setdefault(s["case"],goal),goal)

    def test_protected(self):
        claims={}
        for key,s in self.slots[l.runner].items():
            texts,case,_=self.data[key]
            code=texts[l.INPUT]
            self.assertEqual("Compare.explicit" in code,l.direct(s))
            self.assertEqual("a.all path" in code,not l.direct(s))
            self.assertEqual(l.LEDGER in texts,l.direct(s))
            self.assertIn(".trialPlan rfl",code)
            self.assertNotIn("plan.all",texts[l.PLAN])
            self.assertIn("theorem noEarly",texts[l.PROBE])
            self.assertIn("theorem atRelease",texts[l.PROBE])
            self.assertIn("Path.raceFree",texts[l.AUDIT])
            self.assertIn("fail_if_success exact move",code)
            self.assertNotIn("ProtocolProtectedCompare",case["graph"])
            claims_key=code.partition("structure Certificate")[2].partition("\n\n")[0]
            name=s["case"].capitalize()+"Claim"
            claims_key+=code.partition("abbrev "+name)[2].partition("\n\n")[0]
            self.assertEqual(claims.setdefault(name,claims_key),claims_key)


if __name__=="__main__":
    unittest.main()
