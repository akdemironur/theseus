"""Synthetic routes, source projections and negative controls, without child jobs."""
import sys
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch
import json
import re
import unittest


def forbid(name,_):
    if name in ("os.system","os.fork","os.exec","os.posix_spawn","subprocess.Popen","socket.connect"):
        raise AssertionError(name)


if __name__=="__main__":
    sys.addaudithook(forbid)
D=Path(__file__).resolve().parent
sys.path[:0]=[str(D),str(Path.cwd()/"verification/deterministic")]
import b1_projected_laws as law
sys.path.insert(0,str(D))
import b1_active as a
import b1_recurrence as r

b=law.b
MATRIX=json.loads((b.ROOT/b.BASE/"matrix/plan.json").read_text())
TOOLS=dict(roots=["/invented/lib"],tools={k:dict(path="/invented/bin/"+k)
             for k in ("lean","checker","importer","lake","clang")})


def reports(reader,slot,texts,case):
    logs={k:"" for k in case["order"]}
    for k,v in texts.items():
        for root in re.findall(r"^#print axioms (\S+)$",v,re.M):
            logs[k]+="'"+root+"' depends on axioms: [propext]\n"
    args=slot["case"],slot["arm"]
    checks,types,_=reader.evidence(*args)
    logs[reader.AUDIT]="\n".join(law.expectations(*args,checks,types))+"\n"
    return logs


class Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=[]
        cls.text={}
        for reader in (a.assign,r.assign):
            deps=reader.support()
            for slot in reader.base_slots(MATRIX).values():
                texts,case,files=reader.recipe(D,slot,deps)
                cls.data.append((reader,slot,texts,case,files))
                cls.text[slot["case"],slot["arm"]]=texts

    def test_jobs(self):
        seen=set()
        for reader in (a.assign,r.assign):
            slots=reader.base_slots(MATRIX)
            self.assertEqual(len(slots),4)
            self.assertEqual(set(reader.sources(list(slots.values()))),
                             {p for x,_,_,_,f in self.data if x==reader for p in f})

            def generate(which,approval=None):
                return reader.proposals(D,dict(commit="a"*40),which,approval,MATRIX,TOOLS)

            jobs,missing=generate(slots)
            self.assertFalse(missing)
            self.assertEqual(list(jobs),list(slots))
            approval={k:dict(command=b.key(job),ordinal=0,output=job["output"],wave=i)
                      for i,(k,job) in enumerate(jobs.items(),1)}
            self.assertEqual(generate(slots,approval)[0],jobs)
            for job in jobs.values():
                self.assertEqual(Path(job["argv"][-1]).stem,reader.MEASURED)
                seen.add(job["output"])
            x,y,*_=jobs
            for name in ("command","wave","ordinal","output"):
                with patch.dict(approval[y],{name:1 if name=="ordinal" else approval[x][name]}),self.assertRaises(ValueError):
                    generate(slots,approval)
            for name in ("case","arm","input","controls","replay"):
                with patch.dict(slots[x],{name:"wrong"}),self.assertRaises(ValueError):
                    generate(slots)
            with self.assertRaises(ValueError):
                generate(dict(reversed(slots.items())))
        self.assertEqual(len(seen),8)

    def test_cost(self):
        for reader,slot,texts,case,files in self.data:
            raw=dict(wholeFiles={f:2 for f in files},translated={m:3 for m in case["native"]},
                     generated={k:b.n.lex(v,".lean") for k,v in texts.items()},generatedBytes={})
            prices=reader.prices(case,slot,texts,raw)
            self.assertEqual(sum(prices["withinApplication"].values()),raw["generated"][reader.MEASURED])
            self.assertEqual(sum(raw["generated"].values())+len(files)*2+len(case["native"])*3,prices["allTokens"])
            raw["generated"][reader.MEASURED]+=1
            with self.assertRaises(ValueError):
                reader.prices(case,slot,texts,raw)

    def test_reader(self):
        for reader,slot,texts,case,_ in self.data:
            logs=reports(reader,slot,texts,case)
            body=reader.reports(case,slot,texts,logs)
            names={name for rows in body["declarations"].values() for name,_ in rows}
            self.assertTrue(names>=set(law.flatten(reader.endpoints(slot))+law.flatten(reader.controls(slot))))
            audit=reader.AUDIT
            module,=[key for key,val in logs.items() if "[propext]" in val]
            for k,bad in [(module,logs[module].replace("[propext]","[unapproved]")),
                          (module,logs[module]+logs[module]),(audit,logs[audit]+"unexpected\n"),
                          (audit,logs[audit].replace("forbidden dependency","wrong dependency")),
                          (audit,logs[audit].replace("same statement","different signature")),
                          (audit,logs[audit].replace(slot["arm"],"wrong"))]:
                with patch.dict(logs,{k:bad}),self.assertRaises(ValueError):
                    reader.reports(case,slot,texts,logs)
            for control in law.flatten(reader.controls(slot)):
                with patch.dict(logs,{module:logs[module].replace(control,"wrong")}),self.assertRaises(ValueError):
                    reader.reports(case,slot,texts,logs)

    def test_active(self):
        for site in a.assign.SITES:
            direct,cut=[self.text[site,k] for k in a.assign.ARMS]
            self.assertEqual(direct[a.LINK],cut[a.LINK])
            for source in (direct,cut):
                self.assertIn("theorem stale",source[a.OUT])
                self.assertIn("theorem doubleEntry",source[a.OUT])
                self.assertIn("theorem freeAtEntry",source[a.OUT])
            if site=="growth":
                self.assertIn(":= discard ",direct[a.INPUT])
                self.assertNotIn("cursor.releaseTable",direct[a.INPUT])
                self.assertIn("cursor.releaseTable",cut[a.INPUT])
                self.assertIn("InteractionClient.complete @operation @retireAt",cut[a.LINK])
                self.assertIn("usingPlan.retire",direct[a.INPUT])
            else:
                self.assertIn("current.dispose waitingCode",direct[a.INPUT])
                self.assertIn("framedWrite 0 iprop(emp)",cut[a.INPUT])
                self.assertIn("returning.trans (children.1.trans retirement)",cut[a.INPUT])
                self.assertIn("queued.trans (through.trans later)",cut[a.INPUT])
                self.assertIn("entire.factor",direct[a.LINK])

    def test_recurrence(self):
        for site in r.assign.SITES:
            direct,synth=[self.text[site,k] for k in r.assign.ARMS]
            self.assertEqual(direct[r.OP],synth[r.OP])
            self.assertIn("induction k",direct[r.INPUT])
            self.assertNotIn(".pair.closed ",direct[r.INPUT])
            self.assertIn("Slots.execute",direct[r.INPUT])
            self.assertIn(".pair.closed _ _",synth[r.INPUT])
            self.assertNotIn("theorem directRun",synth[r.INPUT])
            self.assertIn(".apply inv live",synth[r.INPUT])
            for proof in ("advance","machine","dropRank"):
                self.assertIn("Trajectory."+proof,direct[r.OP])
            prefix=r.active(site)
            for current,old in r.matches(site):
                self.assertIn("compareType ``"+prefix+"Trial."+current+" ``"+prefix+old,direct[r.CHECK])
            if site=="checksum":
                self.assertIn("representation.exchange",synth[r.OP])
                self.assertIn("updateAtNode localSlots",synth[r.OP])
                self.assertIn(").frame R",synth[r.OP])

    def test_visibility(self):
        for reader,slot,texts,case,_ in self.data:
            wrong=deepcopy(case)
            dep={"series":"RecurrenceControls","checksum":"RecurrenceCall",
                 "failed-body":"ActiveCutControls","growth":"InteractionClient"}[slot["case"]]
            wrong["graph"][reader.MEASURED]["imports"].append(dep)
            with self.assertRaises(ValueError):
                reader.boundary(wrong,slot["case"],slot["arm"])

    def test_pins(self):
        for reader,path in ((a.assign,a.DTR),(a.assign,"examples/library/body_failure.cpp"),
                            (a.assign,a.DIR+"ActiveCut.lean"),(r.assign,r.DIR+"RecurrenceSeries.lean"),
                            (r.assign,r.DIR+"Recurrence.hpp"),(r.assign,"Theseus/Framework/Recurrence.lean")):
            with patch.dict(reader.PINS,{path:"0"*64}),self.assertRaises(ValueError):
                reader.sources(list(reader.base_slots(MATRIX).values()))


if __name__=="__main__":
    unittest.main()
