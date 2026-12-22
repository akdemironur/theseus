"""Projection checks and invented reports only. No repository or worker launches."""
from copy import deepcopy
import inspect
import json
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch


def forbid(event,_):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(forbid)
HERE = Path(__file__).resolve().parent
V = Path.cwd()/"verification/deterministic"
sys.path[:0] = [str(HERE),str(V)]
import b1_views as v
import b1_matcher_adapter as b
import b1_projection as p

FAKE = dict(roots=["/synthetic/lib"],tools={tool:dict(path="/synthetic/bin/"+tool)
            for tool in "lean checker lake clang importer".split()})
SRC = {"commit":"b"*40}


def simulated(a,slot,texts,case):
    logs = dict.fromkeys(case["order"],"")
    for name in (a.MEASURED,a.CONTROL):
        rows = re.findall(r"^#print axioms (\S+)$",texts[name],re.M)
        if a==b:
            shape,_,matched,_ = a.mode(slot)
            full = {r.split("'")[1].split(".")[-1]:r for r in p.replay.matching.axioms(shape)}
            rows = [full[s] for s in rows]
            if matched and name==a.MEASURED:
                rows.insert(0,json.dumps(p.replay.matching.recipe(shape),sort_keys=True,ensure_ascii=False,
                                         separators=(",",":")))
        else:
            rows = ["'"+s+"' depends on axioms: [propext]" for s in rows]
        logs[name] = "\n".join(rows)+"\n"
    events = texts[a.AUDIT].split("#guard_msgs")[0]
    markers = re.findall(r"^#cpp_expect (\S+)",events,re.M)
    logs[a.AUDIT] = ("".join("matched Theseus.Tests."+s+"\n" for s in markers)+
                     re.findall('^  logInfo "([^"]+)"$',texts[a.AUDIT],re.M)[-1]+"\n")
    return logs


class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix = json.loads((V/"matrix/plan.json").read_text())
        cls.support = {a:a.runner.support() for a in (v,b)}
        cls.slots = {a:a.runner.base_slots(cls.matrix) for a in (v,b)}
        cls.projections = {}
        for a in (v,b):
            for s in cls.slots[a].values():
                cls.projections[a,s["case"],s["arm"]] = (s,*a.runner.recipe(HERE,s,cls.support[a]))

    def test_policy(self):
        self.assertEqual((len(self.slots[v]),len(self.slots[b])),(9,8))
        self.assertTrue(set(self.slots[v]).isdisjoint(self.slots[b]))
        for a,slots in self.slots.items():
            r = a.runner
            for label,k in [("project",4),("sources",1),("approved",6)]:
                inspect.signature(getattr(a,label)).bind(*([None]*k))
            jobs,missing = r.proposals(HERE,SRC,slots,None,self.matrix,FAKE)
            self.assertEqual(list(jobs),list(slots))
            self.assertFalse(missing)
            routes = {k:dict(command=p.key(j),output=j["output"],ordinal=0,wave=i)
                      for i,(k,j) in enumerate(jobs.items(),1)}
            self.assertEqual(r.proposals(HERE,SRC,slots,routes,self.matrix,FAKE)[0],jobs)
            for tag,value in [("command","0"*64),("wave",1),("ordinal",1),("output","same")]:
                wrong = deepcopy(routes)
                wrong[list(wrong)[1]][tag] = value
                with self.assertRaises(ValueError):
                    r.proposals(HERE,SRC,slots,wrong,self.matrix,FAKE)
            with self.assertRaises(ValueError):
                r.proposals(HERE,SRC,dict(reversed(list(slots.items()))),None,self.matrix,FAKE)
            with self.assertRaises(ValueError):
                r.sources(list(slots.values())[:-1])
            extra = dict(next(iter(slots.values())),protocol="paired")
            self.assertEqual(list(r.proposals(HERE,SRC,dict(slots,promotion=extra),None,self.matrix,FAKE)[1]),
                             ["promotion"])

    def test_all(self):
        for a,slots in self.slots.items():
            all_paths = set()
            jobs = a.runner.proposals(HERE,SRC,slots,None,self.matrix,FAKE)[0]
            methods = set()
            for k,s in slots.items():
                job = jobs[k]
                folder = HERE/job["output"]
                texts,case,files = a.runner.recipe(folder,s,self.support[a])
                all_paths.update(files)
                methods.add(texts[a.MEASURED])
                self.assertEqual(list(a.endpoints(s)),s["replay"])
                self.assertEqual(list(a.controls(s)),s["controls"])
                self.assertEqual([x for x in case["order"] if x in texts],list(texts))
                self.assertFalse(case["native"])
                self.assertIn(a.SELF,files)
                self.assertIn(v.SELF,files)
                steps = {row["name"]:row for row in a.runner.steps(folder,dict(limits=a.runner.LIMITS,
                                                                               system=FAKE,case=case))}
                for f in ("env","argv"):
                    self.assertEqual(steps["compile-"+a.MEASURED][f],job[f])
                # Whole-source and object counts are synthetic. No timing evidence.
                raw = dict(wholeFiles=dict.fromkeys(files,2),translated={},
                           generated={m:p.n.lex(t,".lean") for m,t in texts.items()},
                           generatedBytes=dict.fromkeys(texts,13))
                bill = a.runner.prices(case,s,texts,raw)
                self.assertEqual(bill["allTokens"],2*len(files)+sum(raw["generated"].values()))
                self.assertEqual(sum(bill["applicationSplit"].values()),bill["tokens"]["application"])
                with self.assertRaises(ValueError):
                    a.runner.prices(case,s,texts,dict(raw,generated={}))
            self.assertEqual(len(methods),len(slots))
            self.assertEqual(sorted(all_paths),a.sources(list(slots.values())))

    def test_views(self):
        for case in v.SITES:
            cuts = set()
            for arm in v.ARMS:
                s,t,_,_ = self.projections[v,case,arm]
                body,controls,audit = t.values()
                cuts.add(tuple(v.targets(s).items()))
                self.assertIn("⟨generated,sameView,checked link⟩",body)
                self.assertEqual(body.count("_,_,spec⟩ := operation"),len(v.CLIENTS[case]))
                self.assertEqual("Theseus.Framework.Structural.Shape.Valid.preserve" in v.requirements(s)[1],
                                 arm=="generated")
                if case=="reverse":
                    self.assertIn("ChainView.sharedChild",controls)
                    self.assertIn("ChainView.cycle",controls)
                    self.assertEqual("ChainView.reverseDerived" in body,arm!="handwritten")
                    self.assertIn("Theseus.Library.IntList.complete",audit)
                    self.assertEqual("description.materialize" in body,arm=="generated")
                elif case=="queue":
                    self.assertIn("WrappedQueue.missingAllocation",controls)
                    self.assertEqual("Wrapped.representation_eq" in body,arm!="handwritten")
                else:
                    self.assertIn("UniqueDescription.selfAsDistinct",controls)
                    self.assertEqual("theorem heldEq" in body,arm=="bundles")
                    self.assertEqual("registration.active" in body,arm=="generated")
                for x in v.controls(s).values():
                    self.assertIn(x,controls)
                    self.assertIn("``"+x,audit)
            self.assertEqual(len(cuts),1)

    def test_matching(self):
        for case in b.SITES:
            for arm in b.ARMS:
                s,t,_,_ = self.projections[b,case,arm]
                body,controls,audit = t.values()
                shape,choice,selected,checked = b.mode(s)
                self.assertEqual(choice,arm)
                self.assertEqual(selected,arm in ["matcher","both"])
                self.assertEqual(checked,arm in ["adapter","both"])
                self.assertIn("theorem "+b.BITS[shape][selected]+" ",body)
                self.assertNotIn("theorem "+b.BITS[shape][not selected]+" ",body)
                self.assertEqual("cpp_reserve" in body or "cpp_ordered" in body,selected)
                self.assertEqual("RefineQueue.popRule" in body or "RefineUnique.transferRule" in body,checked)
                self.assertIn("fail_if_success",controls)
                self.assertIn("wrongAdapter",controls)
                self.assertIn("missingPermission",controls)
                self.assertIn("#guard_msgs in",audit)
                self.assertIn("results.erase result",audit)
                self.assertIn("Operation.Checked.synthesize",audit)
                self.assertEqual(len(b.endpoints(s)["link"]),2)
                self.assertIn("Take.pair",audit)

    def test_drift(self):
        for a,path in [(v,"QueueDescription"),(b,"MatchQueue")]:
            s,t,c,_ = self.projections[a,"queue",a.ARMS[-1]]
            with self.assertRaises(ValueError),patch.dict(a.PINS,{v.HERE+path+".lean":"0"*64}):
                a.application(s)
            with self.assertRaises(ValueError),patch.object(v,"digest",return_value="0"*64):
                v.sources_for(c)
            with self.assertRaises(ValueError),patch.object(a,"application",return_value="import Queue\n"+t[a.MEASURED]):
                a.runner.recipe(HERE,s,self.support[a])

    def test_records(self):
        for (a,site,arm),(s,t,c,_) in self.projections.items():
            logs = simulated(a,s,t,c)
            read = lambda l: a.runner.reports(c,s,t,l)
            self.assertTrue(read(logs))
            for m in t:
                data = logs[m]
                for wrong in ("",data+data,data+"warning\n","\n".join(reversed(data.splitlines())),
                              data.replace("propext","bad",1) if m!=a.AUDIT else data.replace("checked ","stale ")):
                    with self.assertRaises(ValueError):
                        read(dict(logs,**{m:wrong}))
            if a==b:
                shape,_,selected,_ = b.mode(s)
                raw = logs[a.MEASURED]
                packet = b.expected_trace(shape)
                if selected:
                    self.assertIn(packet,raw)
                    for bad in [packet.replace('"total":','"total":0,"total":'),
                                packet.replace('"tried":','"tried":9,"prior":'),packet.replace("s7:Theseus","s7:Changed"),
                                packet.replace('"path":[0','"path":[1'),packet.replace('"remaining":"','"remaining":"X')]:
                        with self.assertRaises(ValueError):
                            read(dict(logs,**{a.MEASURED:raw.replace(packet,bad)}))
                else:
                    with self.assertRaises(ValueError):
                        read(dict(logs,**{a.MEASURED:packet+"\n"+raw}))


if __name__=="__main__":
    unittest.main()
