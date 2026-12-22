"""Public source and synthetic records only. No plan, compiler or external child."""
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
import b1_cleanup as a
import b1_projection as p

FAKE = dict(roots=["/synthetic/lib"],tools={tool:dict(path="/synthetic/bin/"+tool)
            for tool in "lean checker lake clang importer".split()})
SRC = {"commit":"b"*40}
R = a.runner


def fake(case,texts):
    reports = dict.fromkeys(case["order"],"")
    for m in (a.MEASURED,a.CONTROL):
        names = re.findall(r"^#print axioms (\S+)$",texts[m],re.M)
        reports[m] = "".join(f"'{n}' depends on axioms: [propext]\n" for n in names)
    reports[a.AUDIT] = "".join(s+"\n" for s in re.findall(r'^  logInfo "([^"]+)"$',texts[a.AUDIT],re.M))
    return reports


class Cleanup(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix = json.loads((V/"matrix/plan.json").read_text())
        cls.slots = R.base_slots(cls.matrix)
        cls.support = R.support()
        cls.items = {(s["case"],s["arm"]):(s,*R.recipe(HERE,s,cls.support)) for s in cls.slots.values()}

    def jobs(self,slots=None,routes=None):
        return R.proposals(HERE,SRC,slots or self.slots,routes,self.matrix,FAKE)

    def test_slots(self):
        self.assertEqual(list(self.items),[(s,b) for s in ("recover","growth","stop","catch")
            for b in ("direct","explicit-composition","derived-schedule")])
        jobs,missing = self.jobs()
        self.assertFalse(missing)
        self.assertEqual(list(jobs),list(self.slots))
        self.assertEqual(len({j["output"] for j in jobs.values()}),12)
        routes = {k:dict(command=p.key(v),wave=i,ordinal=0,output=v["output"])
                  for i,(k,v) in enumerate(jobs.items(),1)}
        self.assertEqual(self.jobs(routes=routes)[0],jobs)
        for field,value in (("wave",1),("command","0"*64),("ordinal",1),("output","other")):
            wrong = deepcopy(routes)
            wrong[list(wrong)[1]][field] = value
            with self.assertRaises(ValueError):
                self.jobs(routes=wrong)
        with self.assertRaises(ValueError):
            self.jobs(dict(reversed(list(self.slots.items()))))
        with self.assertRaises(ValueError):
            R.sources(list(self.slots.values())[:-1])
        with self.assertRaises(ValueError):
            R.base_slots({"rows":[dict(next(r for r in self.matrix["rows"] if r["id"]=="cleanup"),controls=[])]})
        extra = dict(next(iter(self.slots.values())),protocol="paired")
        self.assertEqual(list(self.jobs(dict(self.slots,additional=extra))[1]),["additional"])

    def test_projection(self):
        for (site,arm),(s,texts,case,files) in self.items.items():
            body,controls,audit = texts.values()
            self.assertEqual(len(a.endpoints(s)),5)
            self.assertEqual(list(a.controls(s)),s["controls"])
            self.assertEqual(set(a.review_names(s)),set(re.findall(r"^#print axioms (\S+)$",controls,re.M)))
            self.assertIn("Composition.ActiveCut.escaping",controls)
            self.assertIn("checkModules env [`CleanupInput] blocked",audit)
            self.assertIn("Meta.isDefEq",audit)
            for target in a.endpoints(s).values():
                self.assertIn("``"+target,audit)
            self.assertEqual([m for m in case["order"] if m in texts],list(texts))
            self.assertIn(a.SELF,files)
            self.assertNotIn("import BoundaryControls",body)
            self.assertFalse(case["native"])
            visible = p.links.restrict(a.MEASURED,case["graph"],{})["graph"]
            self.assertTrue(a.WITNESS.isdisjoint(visible))
            for m in a.WITNESS & case["graph"].keys():
                self.assertLess(case["order"].index(a.MEASURED),case["order"].index(m))
            self.assertEqual(a.evidence(s)["cuts"],a.evidence(self.items[site,a.DIRECT][0])["cuts"])
            if site=="recover":
                self.assertIn("clean destroy c n a b true",body)
                self.assertIn("clean destroy c n a b false",body)
                self.assertIn("w = [event]",body)
                self.assertEqual("have chain : Drain" in body,arm==a.EXPLICIT)
                self.assertEqual("(schedule proof" in body,arm==a.DERIVED)
                self.assertEqual("(scalar (p := p)" in body,arm==a.DIRECT)
                self.assertIn("Applications.Restoration.onReturn",controls)
                self.assertIn("Applications.Restoration.onThrow",controls)
            elif site=="growth":
                self.assertIn("InteractionClient.complete @operation @release",body)
                self.assertIn("(InteractionLoop.explicit link) (release link)",body)
                self.assertIn("InteractionCleanup.reject",controls)
                self.assertIn("2*v.size+2",controls)
                self.assertEqual("Destruction.body" in body,arm==a.DIRECT)
                self.assertEqual("cursor.releaseTable" in body,arm!=a.DIRECT)
                self.assertEqual("(cut γ).bind (rest γ)" in body,arm==a.EXPLICIT)
                self.assertEqual("(cut 0).replay.path" in body,arm==a.DERIVED)
                self.assertEqual(".next (cut γ) (rest γ)" in body,arm==a.DERIVED)
            else:
                fn,flag,k = a.BOUNDARIES[site]
                self.assertIn(f"Check {fn} (initial {fn}) (send {flag})",body)
                self.assertIn("then [.barrier,.drop,.leave] else []",body)
                self.assertEqual(body.count("Unwinding.scope"),k if arm==a.DIRECT else 0)
                self.assertEqual(body.count("apply Process.leave"),k if arm==a.EXPLICIT else 0)
                self.assertEqual("replay_boundary" in body,arm==a.DERIVED)
                self.assertIn(f"bs.length < {k}",controls)
                self.assertIn("missingStop" if site=="stop" else "wrongCatch",controls)
        self.assertEqual(len(set(t[a.MEASURED] for _,t,_,_ in self.items.values())),12)

    def test_pins_and_visibility(self):
        s,t,case,_ = self.items["recover",a.DERIVED]
        with self.assertRaises(ValueError),patch.dict(a.PINS,{a.DIR+"BoundaryRecovery.lean":"f"*64}):
            a.positive(s)
        with self.assertRaises(ValueError),patch.object(a,"digest",return_value="0"*64):
            a.checked_sources(case)
        with self.assertRaises(ValueError),patch.object(a,"positive",
                return_value="import Theseus.Applications.RecoverWitness\n"+t[a.MEASURED]):
            R.recipe(HERE,s,self.support)
        with self.assertRaises(ValueError):
            a.substitute("repeat repeat",("repeat","x"))

    def test_anchors_and_costs(self):
        jobs,_ = self.jobs()
        seen = set()
        for key,job in jobs.items():
            slot = self.slots[key]
            folder = HERE/job["output"]
            texts,case,files = R.recipe(folder,slot,self.support)
            steps = {s["name"]:s for s in R.steps(folder,dict(limits=R.LIMITS,system=FAKE,case=case))}
            for f in ("argv","env"):
                self.assertEqual(steps["compile-"+a.MEASURED][f],job[f])
            self.assertEqual(job["keys"],[key])
            seen.update(files)
            # Synthetic per-file charges exercise conservation only.
            raw = dict(wholeFiles=dict.fromkeys(files,3),translated={},
                       generated={m:p.n.lex(t,".lean") for m,t in texts.items()},
                       generatedBytes=dict.fromkeys(texts,11))
            bill = R.prices(case,slot,texts,raw)
            self.assertEqual(bill["allTokens"],3*len(files)+sum(raw["generated"].values()))
            self.assertEqual(list(bill["evidence"]),["leaf-proofs","cut-laws","finite-plan","release-lemmas"])
            with self.assertRaises(ValueError):
                R.prices(case,slot,texts,dict(raw,generated={}))
        self.assertEqual(sorted(seen),R.sources(list(self.slots.values())))

    def test_report_mutations(self):
        for s,t,c,_ in self.items.values():
            logs = fake(c,t)
            read = lambda l: R.reports(c,s,t,l)
            self.assertEqual(read(logs)["audit"],a.markers(s))
            for m in t:
                data = logs[m]
                for changed in ("",data+data,data+"warning\n",
                                data.replace("propext","bad",1) if m!=a.AUDIT else data.replace("checked","unknown"),
                                "\n".join(reversed(data.splitlines()))):
                    with self.assertRaises(ValueError):
                        read(dict(logs,**{m:changed}))
            with self.assertRaises(ValueError):
                read(dict(logs,extra=""))
            other = ("recover" if s["case"]!="recover" else "growth",s["arm"])
            with self.assertRaises(ValueError):
                read(dict(logs,**{a.CONTROL:fake(self.items[other][2],self.items[other][1])[a.CONTROL]}))


if __name__=="__main__":
    unittest.main()
