"""Source and synthetic data only. No subprocess or network invocations."""
from copy import deepcopy
from pathlib import Path
import json
import re
import sys
import unittest
from unittest.mock import patch


def forbid(event, _):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(forbid)
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_transport as a

SYSTEM = dict(roots=["/fake/lib"], tools={tool:dict(path="/fake/bin/"+tool)
              for tool in "lean checker lake clang importer".split()})
FAKE = dict(commit="a"*40)
DUPS = ["proof occurrence Theseus.Framework.Transport."+suffix+
        " in Stable also resolves in Theseus.Framework.TransportBody"
        for suffix in ("Shift.action.eq_1","Action.mk.congr_simp")]


def synthetic(m, case, texts):
    if m==a.AUDIT:
        return "\n".join(DUPS)
    if m in case["native"]:
        return ""
    text = texts.get(m)
    if text is None:
        text = (a.ROOT/case["graph"][m]["path"]).read_text()
    ns = dict(Stable="Pair.Stable", StableControls="Pair.Stable", CombinedLinks="Combined.Native",
              CombinedWitness="Combined.Reachable", Transport="TransportTest").get(m,m)
    return "\n".join("'"+ns+"."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
                     for name in re.findall(r"^#print axioms (\S+)", text,re.M))


class Transport(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix = json.loads((a.ROOT/a.BASE/"matrix/plan.json").read_text())
        cls.slots = a.base_slots(cls.matrix)
        cls.series = list(cls.slots.values())
        cls.deps = a.support()
        cls.reader = a.helper("package-audit/check.py")

    def proposals(self, slots=None, routes=None):
        return a.proposals(HERE, FAKE, slots or self.slots, routes, self.matrix, SYSTEM)

    def test_roster_and_authentication(self):
        jobs, missing = self.proposals()
        self.assertEqual(missing,{})
        self.assertEqual(list(jobs),list(self.slots))
        self.assertEqual(len({j["output"] for j in jobs.values()}),8)
        routes = {k:dict(command=a.key(j),ordinal=0,wave=i,output=j["output"]) for i,(k,j) in enumerate(jobs.items(),1)}
        self.assertEqual(jobs,self.proposals(routes=routes)[0])
        left,right = list(jobs)[:2]
        for field in ("command","wave","output","ordinal"):
            copy = deepcopy(routes)
            copy[right][field] = 1 if field=="ordinal" else copy[left][field]
            with self.assertRaises(ValueError):
                self.proposals(routes=copy)
        for f in ("controls","replay","arm","trial","policy","condition","lane"):
            with self.assertRaises(ValueError):
                self.proposals(dict(self.slots,**{left:dict(self.slots[left],**{f:[]})}))
        with self.assertRaises(ValueError):
            self.proposals(dict(reversed(list(self.slots.items()))))
        with self.assertRaises(ValueError):
            a.sources(self.series[1:])
        paired = dict(self.slots, promotion=dict(self.series[0],protocol="paired"))
        self.assertIn("promotion", self.proposals(paired)[1])
        with patch.dict(a.PINS, {a.DIR+"GeneralA.lean":"0"*64}), self.assertRaises(ValueError):
            a.support()

    def test_anchors_graph_and_worker_order(self):
        files = set()
        gen = a.n.phases.generate
        for k,job in self.proposals()[0].items():
            folder = HERE/job["output"]
            slot = self.slots[k]
            texts,case = a.design(folder,slot,self.deps)
            files.update(a.inputs(case,texts))
            self.assertEqual(set(texts),{"ShiftRoutes","ShiftResults","ShiftReject","ShiftAudit"})
            self.assertEqual((len(case["native"]),len(case["order"]),len(case["graph"])),(13,68,274))
            self.assertEqual(set(case["native"]),set(gen.UNITS))
            commands = {step["name"]:step for step in a.steps(folder,dict(system=SYSTEM,case=case))}
            self.assertEqual(len(commands),98)
            anchor = commands["compile-ShiftRoutes"]
            self.assertEqual([job["argv"],job["env"]],[anchor["argv"],anchor["env"]])
            self.assertEqual(commands["replay"]["argv"][1:],["-v",*case["order"]])
            self.assertNotIn("fresh",commands)
            for m,u in gen.UNITS.items():
                write = commands["write-"+m]["argv"]
                read = commands["read-"+m]["argv"]
                self.assertEqual(write,read+["--write"])
                self.assertEqual(read[1:],u.command(folder/"trial/translations"/(m+".lean"))[1:])
            graph = case["graph"]
            through = set(case["order"][:case["order"].index("ShiftRoutes")])
            self.assertFalse(through.intersection({"CombinedWitness","ShiftReject","ShiftResults","StableControls"}))
            expected = {"prefix-rebuild": {"DirectA"} if slot["case"]=="api-a" else {"DirectB","PrefixBinding"},
                        "manual-parameterization":{"General"+a.SITES[slot["case"]][0]},
                        "stable-name":{"Stable","General"+a.SITES[slot["case"]][0]}, "transport":set()}
            self.assertEqual(set(graph["ShiftRoutes"]["imports"]),{"ShiftClients"} | expected[slot["arm"]])
        self.assertEqual(set(a.sources(self.series)),files)
        self.assertTrue(set(a.archives()+["Theseus/Framework/Transport.lean","tests/framework/Transport.lean",
                        "examples/deterministic/combined.cpp","tests/framework/clients/CombinedWitness.lean"])<=files)
        self.assertTrue(all((a.ROOT/f).is_file() for f in files if f!=a.SELF))

    def test_proof_cuts(self):
        for slot in self.series:
            texts,case = a.design(HERE,slot,self.deps)
            app,obs,bad,audit = texts.values()
            method = a.ARMS[slot["arm"]]
            side,order = a.SITES[slot["case"]]
            op,link = method+side,method+order
            for label,text,orig in [(op,app,"ShiftRoutes"),(link,app,"ShiftRoutes"),(link,obs,"ShiftResults")]:
                decl = re.search(r"^theorem "+label+r" :.*(?:\n  .*)?",text,re.M)[0]
                self.assertIn(decl,(a.ROOT/a.DIR/(orig+".lean")).read_text())
            self.assertEqual(re.findall(r"^theorem ((?:manual|prefix|stable|transport)\w+)",app,re.M),[op,link])
            self.assertEqual(re.findall(r"^theorem ((?:manual|prefix|stable|transport)\w+)",obs,re.M),[link])
            self.assertIn("certify ShiftRoutes."+link+" Reachable.walk"+order+" Reachable.storage"+order,obs)
            self.assertIn("Complete Pair.client"+order+" 7 19",app)
            self.assertEqual(("aggregateB" in app,"aggregateB" in audit),(op=="prefixB",)*2)
            self.assertIn("checkPass env [``"+op+"]",audit)
            self.assertIn("inspect ``ShiftClients.link"+order,audit)
            self.assertIn("ShiftReject.rebuilt] direct []",audit)
            self.assertIn("ShiftTest."+side.lower()+".Checked Pair."+side.lower()+" Pair.client"+order,bad)
            self.assertEqual("lostOutside" in bad,side=="B")
            self.assertIn("TransportTest.rejectDroppedChoice",audit)
            self.assertNotIn("sorry",app+obs+bad+audit)
            wrong = dict(texts,ShiftRoutes="import CombinedWitness\n"+app)
            with patch.object(a,"projections",return_value=wrong), self.assertRaises(ValueError):
                a.design(HERE,slot,self.deps)

    def test_reports_and_bad_origins(self):
        for slot in self.series:
            texts,case = a.design(HERE,slot,self.deps)
            observed = {m:a.report(self.reader,case,texts,m,synthetic(m,case,texts))
                        for m in case["order"] if m not in case["native"]}
            self.assertEqual(a.roles(slot,observed),a.endpoints(slot))
            for m in ("ShiftRoutes","StableControls","ShiftReject","CombinedWitness","LinkedShift","Transport"):
                copy = deepcopy(observed)
                copy[m]["axioms"] = []
                with self.assertRaises(ValueError):
                    a.roles(slot,copy)
        for lines in ([], DUPS[:1], DUPS[::-1], DUPS*2, [x.replace("Stable","DirectA") for x in DUPS]):
            with self.assertRaises(ValueError):
                a.report(self.reader,case,texts,a.AUDIT,"\n".join(lines))
        raw = synthetic("ShiftRoutes", case,texts)
        for bad in (raw.replace("propext","sorryAx"),raw.replace("ShiftRoutes.","Other."), raw+"\nwarning", ""):
            with self.assertRaises(ValueError):
                a.report(self.reader,case,texts,"ShiftRoutes",bad)

    def test_synthetic_receipt_rejects_before_inspection(self):
        key,job = next(iter(self.proposals()[0].items()))
        slot = self.slots[key]
        folder = HERE/job["output"]
        texts,case = a.design(folder,slot,self.deps)
        ctx = dict(system=SYSTEM,case=case)
        steps = list(a.steps(folder,ctx))
        support = steps[0]
        self.assertEqual(support["name"],"support")
        # No fake proof artifacts. Supply only the first child log, never a completed receipt.
        log = a.stage_file(folder,"support","log")
        first = dict(startNs=2,endNs=3,userUs=1,systemUs=1,exit=0,peakKiB=12)
        row = a.stage_row(support,HERE/"test_b1_transport.py",first,1,6,None)
        row["log"] = log.name
        row["log_sha256"] = "a"*64
        supplied = texts.copy()
        with patch.object(a.replay,"verify",side_effect=AssertionError("reached approval")), \
                patch.object(a,"digest",side_effect=lambda p:"a"*64 if p==log else a.n.digest(p)), \
                patch.object(Path,"read_bytes",autospec=True,side_effect=lambda p:supplied[p.stem].encode()):
            def reject(events,stamp):
                with patch.object(a.replay,"read",return_value=stamp), self.assertRaises(ValueError):
                    a.record(folder,ctx,texts,slot,job,"a"*64,1,6,events)
            for badrow in (dict(row,log="another.log"),dict(row,status=1),dict(row,command=[]),
                           dict(row,wall_s=0),dict(row,log_sha256="b"*64),dict(row,after="0"*64)):
                reject([first,first],badrow)
            for field,value in (("startNs",3),("endNs",7),("userUs",-1),("peakKiB",0),("exit",99)):
                reject([dict(first,**{field:value}),first],row)
            # A valid first child alone is also insufficient.
            reject([first],row)
            with patch.dict(texts,ShiftRoutes=""):
                reject([],row)

    def test_disjoint_prices_and_time(self):
        files = a.sources(self.series)
        original = {f:a.n.lex((a.ROOT/f).read_text(),Path(f).suffix) for f in files
                    if f.endswith((".lean",".hpp",".cpp"))}
        for i,slot in enumerate(self.series):
            texts,case = a.design(HERE,slot,self.deps)
            prices = dict(wholeFiles=original,generated={m:a.n.lex(s,".lean") for m,s in texts.items()},
                          translated={m:1 for m in case["native"]},generatedBytes={m:1 for m in texts})
            bill = a.partitions(case,slot,prices)
            self.assertEqual(bill["pairedReference"]["increment"],[4417,5242,7682,7147][i%4])
            self.assertGreater(bill["throughApplication"],bill["tokens"]["application"]*10)
            self.assertEqual(sum(bill["tokens"].values()),bill["allTokens"])
            self.assertIn("tests/framework/OwnerDestroy.lean",bill["byStage"]["prerequisite"])
            self.assertIn("Theseus/Framework/Transport.lean",bill["byStage"]["prebuilt"])
            self.assertIn("tests/framework/clients/CombinedWitness.lean",bill["byStage"]["witnessSupport"])
            self.assertIn("tests/framework/shift/ShiftAudit.lean",bill["byStage"]["originals"])
            stages = list(a.steps(HERE,dict(case=case,system=SYSTEM)))
            event = dict(startNs=1,endNs=3,peakKiB=123,userUs=1,systemUs=2)
            rows = [(step["name"],event) for step in stages]
            timing = a.summarize(case,rows,1,201)
            self.assertEqual(timing["otherNs"],4)
            self.assertEqual(sum(x["commands"] for x in timing["stages"].values()),98)
            with self.assertRaises(ValueError):
                a.summarize(case,rows,1,196)
        for f in ("Theseus/Framework/Transport.lean","tests/framework/OwnerDestroy.lean"):
            bad = deepcopy(prices)
            del bad["wholeFiles"][f]
            with self.assertRaises(ValueError):
                a.partitions(case,slot,bad)
        bad = deepcopy(prices)
        bad["wholeFiles"][a.archives()[0]] -= 1
        with self.assertRaises(ValueError):
            a.partitions(case,slot,bad)


if __name__ == "__main__":
    unittest.main()
