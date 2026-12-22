"""Inspect just public templates and synthetic command/reader fixtures, with no child processes."""
from copy import deepcopy
import json
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch


def forbid(event, _):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(forbid)
HERE = Path(__file__).resolve().parent
V = Path.cwd()/"verification/deterministic"
sys.path[:0] = [str(HERE),str(V)]
import b1_loop_cleanup as a
import b1_recovery as b
import b1_projection as p

FAKE = dict(roots=["/synthetic/lib"],tools={tool:dict(path="/synthetic/bin/"+tool)
            for tool in "lean checker lake clang importer".split()})
SRC = {"commit":"b"*40}


def fake(mod,slot,texts,case):
    data = dict.fromkeys(case["order"],"")
    for m,text in texts.items():
        names = re.findall(r"^#print axioms (\S+)$",text,re.M)
        data[m] = "".join(f"'{n}' depends on axioms: [propext]\n" for n in names)
    audit = texts[mod.AUDIT]
    lines = ["matched "+n for n in re.findall(r"^#cpp_expect (\S+) :",audit,re.M)]
    if slot["case"]=="placement":
        lines += [f"proof occurrence Theseus.Logic.resume.{family}_{i} in RenewCancel also resolves in RecoveryInput"
                  for i in range(4,0,-1) for family in ("match_1.congr_eq","eq")]
    lines += re.findall(r'^  logInfo "([^"]+)"$',audit,re.M)
    data[mod.AUDIT] = "\n".join(lines)+"\n"
    return data


class Lifetime(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix = json.loads((V/"matrix/plan.json").read_text())
        cls.slots = {m:m.runner.base_slots(cls.matrix) for m in (a,b)}
        cls.deps = {m:m.runner.support() for m in cls.slots}
        cls.items = {m:{(s["case"],s["arm"]):(s,*m.runner.recipe(HERE,s,cls.deps[m]))
                     for s in slots.values()} for m,slots in cls.slots.items()}

    def jobs(self,m,slots=None,routes=None):
        return m.runner.proposals(HERE,SRC,slots or self.slots[m],routes,self.matrix,FAKE)

    def test_slots(self):
        self.assertEqual(list(self.items[a]),[(s,c) for s in ("growth","partial")
            for c in ("direct","inferred-loop","composed-cleanup","both")])
        self.assertEqual(list(self.items[b]),[(s,c) for s in ("growth","recover","placement","unique")
            for c in ("explicit","public")])
        outputs = set()
        for m,slots in self.slots.items():
            jobs,missing = self.jobs(m)
            self.assertFalse(missing)
            self.assertEqual(list(slots),list(jobs))
            outputs.update(j["output"] for j in jobs.values())
            routes = {k:dict(command=p.key(v),wave=i,ordinal=0,output=v["output"])
                      for i,(k,v) in enumerate(jobs.items(),1)}
            self.assertEqual(self.jobs(m,routes=routes)[0],jobs)
            for field,value in (("wave",1),("command","0"*64),("ordinal",1),("output","other")):
                wrong = deepcopy(routes)
                wrong[list(wrong)[1]][field] = value
                with self.assertRaises(ValueError):
                    self.jobs(m,routes=wrong)
            with self.assertRaises(ValueError):
                self.jobs(m,dict(reversed(list(slots.items()))))
            with self.assertRaises(ValueError):
                m.sources(list(slots.values())[:-1])
            with self.assertRaises(ValueError):
                row = next(x for x in self.matrix["rows"] if x["id"]==m.runner.ROW)
                m.runner.base_slots({"rows":[dict(row,controls=[])]})
            extra = dict(next(iter(slots.values())),protocol="paired")
            self.assertEqual(list(self.jobs(m,dict(slots,additional=extra))[1]),["additional"])
        self.assertEqual(len(outputs),16)

    def test_loop(self):
        seen = set()
        for (site,arm),(s,t,c,_) in self.items[a].items():
            body,review,audit = t.values()
            seen.add(body)
            self.assertEqual(list(a.controls(s)),["proof:lost-action","proof:unpaid-cost"])
            self.assertEqual(len(a.targets(s)),6)
            self.assertIn("checkParts env [`LoopInput]",audit)
            self.assertFalse(c["native"])
            joint = arm in ("inferred-loop","both")
            cuts = arm in ("composed-cleanup","both")
            base = self.items[a][site,"direct"][0]
            self.assertEqual(list(a.targets(s).values()),list(a.targets(base).values()))
            if site=="growth":
                self.assertIn("run link (InteractionLoop."+("inferred" if joint else "explicit")+
                               " link) ("+("composed" if cuts else "manual")+" link)",body)
                self.assertIn("InteractionClient.complete",body)
                self.assertIn("theorem shortfall",review)
                self.assertIn("("+a.endpoints(s)["operation"].split(".")[-1]+" link (i:=i)",review)
                self.assertIn("wrong.length ≤ v.size",review)
                self.assertIn("fee < 2*v.size+2",review)
                self.assertIn("InteractionCleanup.shortfall",audit)
                self.assertNotIn("InteractionCleanup.shortfall",body)
            else:
                self.assertEqual("theorem derivedLoop " in body,joint)
                self.assertEqual("namespace Composed" in body,cuts)
                self.assertIn("Separate.Partial.Target",body)
                self.assertEqual(len(a.endpoints(s)["link"]),3)
                for name in ("lostAction","unpaid","missingCell","missingLeave"):
                    self.assertIn(name,review)
                    self.assertIn(name,audit)
        self.assertEqual(len(seen),8)

    def test_recovery(self):
        seen = set()
        for (site,arm),(s,t,c,_) in self.items[b].items():
            body,link,audit = t[b.MEASURED],t[b.LINK],t[b.AUDIT]
            seen.add(body)
            public = arm=="public"
            sibling,other,_,_ = self.items[b][site,"explicit" if public else "public"]
            self.assertEqual(b.fixed(s),b.fixed(sibling))
            self.assertEqual(b.endpoints(s),b.endpoints(sibling))
            self.assertEqual(t[b.LINK],other[b.LINK])
            statements = lambda text:text.split("#print axioms",1)[0]
            self.assertEqual(statements(t[b.REVIEW]),statements(other[b.REVIEW]))
            lines = lambda text:re.findall(r"^#print axioms (\S+)$",text,re.M)
            self.assertEqual(lines(body),lines(other[b.MEASURED]))
            self.assertEqual(lines(body),b.endpoints(s)["client"])
            self.assertIn("checkPass env clients [secret] []",audit)
            self.assertIn("checkPass env installed [] [secret]",audit)
            self.assertIn("checkPass env installed [secret] []",audit)
            self.assertIn("if leaked then throwError",audit)
            self.assertEqual(s["controls"],list(b.controls(s)))
            self.assertTrue(b.WITNESSES.isdisjoint(p.links.restrict(b.LINK,c["graph"],c["native"])["graph"]))
            if site=="growth":
                self.assertEqual("Caller.complete" in body,public)
                self.assertEqual("Caller.explicitComplete" in body,not public)
                self.assertIn("Caller.Spec program c",body)
                self.assertIn("Caller.Complete program 42",body)
            elif site=="recover":
                self.assertEqual("theorem sample" in body,not public)
                self.assertIn("38 ∨",body)
                self.assertIn("193",body)
                self.assertIn("checked linked",link)
                self.assertIn("publicMain linked",link)
                self.assertIn("wrongRecoveryHistory",t[b.REVIEW])
            elif site=="placement":
                self.assertEqual("bothOrders pub h g" in body,public)
                self.assertEqual("Arguments.ret reads" in body,not public)
                self.assertEqual(c["native"],{"RenewProgram":b.NATIVE})
                self.assertIn("theorem directResult",link)
                self.assertIn("theorem composedResult",link)
                self.assertIn("theorem noStaleRead",t[b.REVIEW])
                self.assertIn("theorem witness",t["RecoveryReach"])
            else:
                self.assertEqual("movements spec fx fy fz" in body,public)
                self.assertEqual("have path : Span" in body,not public)
                self.assertIn("Receipt programB 20 word 42",link)
                self.assertIn("theorem noLoss",t[b.REVIEW])
                self.assertIn("actualCuts",t[b.REVIEW])
        self.assertEqual(len(seen),8)


    def test_controls(self):
        for m,items in self.items.items():
            for slot,texts,case,_ in items.values():
                data = fake(m,slot,texts,case)
                read = lambda logs:m.runner.reports(case,slot,texts,logs)
                self.assertEqual(read(data)["checks"],data[m.AUDIT].splitlines())
                with self.assertRaises(ValueError):
                    read(dict(data,extra=""))
                with self.assertRaises(ValueError):
                    read(dict(reversed(list(data.items()))))
                for name in texts:
                    log = data[name]
                    wrong = [log+"warning\n"]
                    if log:
                        wrong += ["",log+log,log.replace("propext","bad",1) if name!=m.AUDIT else
                                  log.replace("checked","unknown")]
                    if slot["case"]=="placement" and name==m.AUDIT:
                        wrong += [log.replace(".eq_4",".eq_3"),log.replace("congr_eq_1","congr_eq_4"),
                                  log.replace("match_1.congr_eq","eq"),log.replace("in RenewCancel","in RecoveryLink")]
                    for changed in wrong:
                        with self.assertRaises(ValueError):
                            read(dict(data,**{name:changed}))

    def test_pins_and_visibility(self):
        for m in (a,b):
            with self.assertRaises(ValueError),patch.dict(m.PINS,{next(iter(m.PINS)):"0"*64}):
                m.runner.support()
        s,t,_,_ = self.items[a]["growth","both"]
        for bad in ["import Theseus.Library.Mini.Witness\n"+t[a.MEASURED],
                    self.items[a]["growth","direct"][1][a.MEASURED]]:
            with self.assertRaises(ValueError),patch.object(a,"application",return_value=bad):
                a.runner.recipe(HERE,s,self.deps[a])
        s,t,c,_ = self.items[b]["placement","explicit"]
        for unit in ("RenewProgram","RenewCancel","RecoveryReach"):
            bad = deepcopy(c)
            bad["graph"][b.MEASURED]["imports"].append(unit)
            with self.assertRaises(ValueError):
                b.boundaries(bad,s)
        bad = deepcopy(c)
        bad["native"]["RenewProgram"]["definition"] += "Other"
        with self.assertRaises(ValueError):
            b.boundaries(bad,s)

    def test_anchors_and_costs(self):
        for m in (a,b):
            jobs,_ = self.jobs(m)
            r = m.runner
            seen = set()
            for key,job in jobs.items():
                slot = self.slots[m][key]
                folder = HERE/job["output"]
                texts,case,files = r.recipe(folder,slot,self.deps[m])
                steps = {s["name"]:s for s in r.steps(folder,dict(limits=r.LIMITS,system=FAKE,case=case))}
                for f in ("argv","env"):
                    self.assertEqual(steps["compile-"+m.MEASURED][f],job[f])
                self.assertEqual(job["keys"],[key])
                seen.update(files)
                self.assertIn(m.SELF,files)
                if slot["case"]=="placement":
                    self.assertIn("write-RenewProgram",steps)
                    self.assertIn("tests/framework/renew.cpp",files)
                raw = dict(wholeFiles=dict.fromkeys(files,3),translated=dict.fromkeys(case["native"],5),
                           generated={name:p.n.lex(text,".lean") for name,text in texts.items()},
                           generatedBytes=dict.fromkeys(texts,11))
                bill = r.prices(case,slot,texts,raw)
                self.assertEqual(bill["allTokens"],3*len(files)+5*len(case["native"])+sum(raw["generated"].values()))
                self.assertEqual(bill["tokens"]["application"],raw["generated"][m.MEASURED])
                row = next(x for x in self.matrix["rows"] if x["id"]==r.ROW)
                self.assertEqual(list(bill["evidence"]),row["charge"])
                if m==a:
                    self.assertEqual(sum(bill["applicationSplit"].values()),bill["tokens"]["application"])
                else:
                    self.assertEqual(bill["tokens"]["installation"],raw["generated"][b.LINK])
                with self.assertRaises(ValueError):
                    r.prices(case,slot,texts,dict(raw,generated={}))
                with self.assertRaises(ValueError):
                    r.prices(case,slot,texts,dict(raw,wholeFiles={}))
            self.assertEqual(sorted(seen),r.sources(list(self.slots[m].values())))


if __name__=="__main__":
    unittest.main()
