"""Static projection and process-free synthetic protocol checks. No trial files."""
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch
import json
import re
import sys
import unittest


def forbid(event, args):
    if event in {"subprocess.Popen", "os.system", "os.fork", "os.exec", "os.posix_spawn", "socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(forbid)
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import b1_linked_infer as a

FAKE = dict(roots=["/fake/lib"], tools={tool:dict(path="/fake/bin/"+tool)
            for tool in "lean checker lake clang importer".split()})
AX = "propext, Classical.choice, Quot.sound"


def axioms(name, axioms=AX):
    return f"'{name}' depends on axioms: [{axioms}]"


class Linked(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        matrix = json.loads((a.ROOT/a.BASE/"matrix/plan.json").read_bytes())
        cls.matrix = dict(matrix, rows=[r for r in matrix["rows"] if r["id"] in {"candidate", "infer"}])
        cls.slots = a.n.rows(cls.matrix)
        cls.series = [s for s in cls.slots.values() if s["case"] in a.SITES and s["row"] == "infer"]
        cls.support = a.links.support()

    def slot(self, site, arm):
        s, = [s for s in self.series if s["case"] == site and s["arm"] == arm]
        return s

    def proposals(self, slots=None, routes=None):
        return a.proposals(HERE, {"commit":"2"*40}, slots or self.slots, routes, self.matrix, FAKE)

    def test_scope(self):
        jobs, missing = self.proposals()
        self.assertEqual(list(jobs), ["slot/"+x["slot"] for x in self.series])
        self.assertEqual(len(jobs), 24)
        self.assertEqual(len(missing), 24)
        self.assertEqual(len({j["output"] for j in jobs.values()}), 24)
        self.assertFalse(any(self.slots[k]["row"] == "candidate" for k in [*jobs,*missing]))
        routes = {k:dict(command=a.key(j), ordinal=0, output=j["output"], wave=i)
                  for i,(k,j) in enumerate(jobs.items(),1)}
        self.assertEqual(self.proposals(routes=routes)[0], jobs)
        first, second = list(jobs)[:2]
        for field in ("command", "output", "wave", "ordinal"):
            bad = deepcopy(routes)
            bad[second][field] = 1 if field == "ordinal" else routes[first][field]
            with self.assertRaises(ValueError):
                self.proposals(routes=bad)
        for field in ("controls", "replay"):
            bad = deepcopy(self.slots)
            bad[first][field].pop()
            with self.assertRaises(ValueError):
                self.proposals(bad)
        extra = dict(self.slots, promoted=dict(self.slots[first], protocol="paired"))
        self.assertIn("promoted", self.proposals(extra)[1])
        with self.assertRaises(ValueError):
            self.proposals(dict(reversed(self.slots.items())))

    def test_graph_and_sources(self):
        jobs = self.proposals()[0]
        all_files = set()
        for slot in self.series:
            job = jobs["slot/"+slot["slot"]]
            folder = HERE/job["output"]
            texts, case = a.design(folder, slot, self.support)
            files = a.inputs(case, slot, texts)
            all_files.update(files)
            self.assertFalse(any(f.startswith("/") for f in files))
            order = case["order"]
            self.assertEqual(order[-1], "NumericCheck")
            for name in ("PropagationControls", "EraseHelperControls" if slot["case"] == "erase"
                         else "ScanWitness" if slot["case"] == "scan" else "Theseus.Library.IntList.Witness"):
                self.assertLess(order.index("NumericInput"), order.index(name))
            commands = list(a.steps(folder, dict(case=case, system=FAKE)))
            anchor, = [st for st in commands if st["name"] == "compile-NumericInput"]
            self.assertEqual((anchor["argv"],anchor["env"]),(job["argv"],job["env"]))
            self.assertEqual([s["name"] for s in commands[-3:]],["replay","fresh","fresh-input"])
            # A path appearing in the support of multiple modules is charged once.
            paths = {p:1 for p in files if p.endswith((".lean",".py",".cpp",".hpp"))}
            prices = a.partitions(case, texts, slot, dict(wholeFiles=paths))
            active = [p for group in prices["active"].values() for p in group]
            self.assertCountEqual(active + list(prices["archiveOnly"]) + list(prices["toolRoster"]), list(paths))
            self.assertFalse(set(a.archives(slot)) & set(active))
            if a.returned(slot):
                self.assertEqual(texts["LinkedCells"].replace("import NumericInput", "import EraseReturned"),
                                 a.read("ReturnedCells"))
                self.assertLess(order.index("NumericInput"), order.index("LinkedCells"))
                self.assertNotIn("EraseReturned",case["graph"])
                self.assertIn("LinkedResult",order)
        self.assertEqual(a.sources(self.series), sorted(all_files))
        with self.assertRaises(ValueError):
            a.sources(self.series[1:])

    def test_measured_and_downstream(self):
        for slot in self.series:
            op, main = (a.endpoints(slot)[key] for key in ("operation", "link"))
            body, check = a.application(slot), a.audit(slot)
            self.assertEqual(list(a.endpoints(slot)), slot["replay"])
            self.assertIn("theorem "+op.split(".")[-1]+" :", body)
            self.assertIn("theorem "+main.split(".")[-1]+" :", body)
            self.assertEqual(re.findall(r"^#print axioms (\S+)$",body,re.M)[-2:], [op,main])
            self.assertNotIn("witness",body)
            self.assertNotIn("PropagationControls",body)
            for field in ["Kernel.isDefEqGuarded", "x.eta.equal (mkConst ``"+op,
                          "checkPass env [``"+main, "PropagationControls.stalled", "noGhost",
                          "PropagationControls."+a.n.CONTROL[slot["case"]][1], "exactResult", "witness"]:
                self.assertIn(field,check)
            required, blocked = a.targets(slot)
            self.assertIn(main, required)
            self.assertIn(op, required)
            for dep in required:
                if "." not in dep or dep.startswith("Basis."):
                    continue
                if not dep.startswith(("Erase.","Theseus.")):
                    dep = ("Theseus." if dep.startswith(("Library.","Framework.")) else a.PREFIX) + dep
                self.assertFalse(any(dep == x or dep.startswith(x+".") for x in blocked), dep)
            if slot["arm"] in a.n.NUMERIC:
                self.assertEqual(len(re.findall(r"^theorem ", body, re.M)), 5 if slot["case"]=="scan" else 3)
                self.assertIn("theorem hand ", body)
            if slot["arm"] == "with-lemma":
                self.assertIn("fail_if_success cpp_aux_lookup",body)
                self.assertIn("List.rec",check)
            if slot["arm"] == "physical":
                self.assertIn({"reverse":"staleGeneration", "erase":"wrongGeneration",
                               "scan":"PhysicalScan.wrongFinal"}[slot["case"]], check)
                if slot["case"] == "erase":
                    self.assertIn("TraceBuffer.forget checked",body)
                    self.assertIn(a.PREFIX+"TraceBuffer.Run.loop",required)
                    self.assertIn("Theseus.Framework.Buffer.implement",blocked)
                elif slot["case"] == "scan":
                    self.assertIn("PhysicalScan.invoke", required)
                    self.assertIn(a.PREFIX+"Skipped.provide", blocked)
                else:
                    self.assertIn("InferTurn.effect",required)
                    self.assertIn("Theseus.Tests.InferTurn.manualFrame",blocked)

    def test_scan_sites(self):
        for slot in self.series:
            if slot["case"] != "scan":
                continue
            texts, case = a.design(HERE, slot, self.support)
            measured, checks = texts[a.MEASURED], texts[a.AUDIT]
            names = set(case["graph"])
            self.assertEqual(case["native"]["ScanProgram"],a.links.scan_unit())
            self.assertEqual(case["native"]["Program"]["definition"],"Erase.program")
            self.assertFalse({"ScanManual","ScanHelper","ScanNumeric","ScanAssisted","ScanFrame",
                              "ScanAudit","ScanControl"} & names)
            self.assertIn("checkModules env [`ScanCaller,`ScanPublic]",checks)
            for test in ("wrongMode","wrongWindow","wholeArrayRejected","Skipped.crossed",
                         "PropagationControls.terminal","PhysicalScan.rejected"):
                self.assertIn(test, checks)
            for m in ("ScanCaller", "ScanInstall", a.MEASURED, "ScanWitness", "PhysicalReject", a.AUDIT):
                self.assertIn(m,case["order"])
            if slot["arm"]=="physical":
                self.assertIn("PhysicalScan.invoke", measured)
                self.assertNotIn("Skipped.",measured)
            else:
                choice = slot["arm"]=="with-lemma"
                self.assertIn("Skipped.provide",measured)
                self.assertEqual("theorem generated : Restore" in measured,choice)
                self.assertEqual("theorem manual : Restore" in measured,not choice)
                self.assertEqual("fail_if_success cpp_aux_lookup" in measured,choice)
                self.assertEqual("cpp_aux_lookup" in measured,choice)
            self.assertIn(a.origin("ScanAudit"),a.archives(slot))

    def test_drift_or_early_control(self):
        s = self.slot("erase","physical")
        with patch.dict(a.PINS, EraseReturned="e"*64):
            with self.assertRaises(ValueError):
                a.design(HERE,s,self.support)
        graph, native = deepcopy(self.support)
        graph["EraseFold"]["imports"].append("EraseHelperControls")
        with self.assertRaises(ValueError):
            a.design(HERE,s,(graph,native))
        graph, native = deepcopy(self.support)
        graph["TurnOperation"]["imports"].append("TurnNumeric")
        with self.assertRaises(ValueError):
            a.design(HERE,self.slot("reverse","mathematical"),(graph,native))

    def test_marker(self):
        slot = self.slot("reverse", "no-fields")
        root = a.PREFIX+"InferTurn.fieldsBody"
        reports = [axioms(root), axioms(a.PREFIX+"InferTurn.fieldsMain")]
        profile = "(PropagationCases.profile PropagationCases.Loop.reverse)"
        goals = [f"Initial (Fields {profile})", f"Preserve {profile}\n  (Fields {profile})"]
        def supply(gs, name=root):
            return json.dumps(dict(root=name,residuals=gs),separators=(",",":"))
        trace = [supply(goals), *reports]
        self.assertEqual(a.marker(slot,trace)["numeric"]["residuals"],goals)
        for bad in [[supply(goals[::-1]),*reports], [supply([]),*reports],
                    [supply(goals,root+"2"),*reports],
                    [supply(goals).replace("reverse","erase"),*reports], trace[:-1],
                    [supply(goals),*reports[::-1]], [*trace,"warning: extra"]]:
            with self.assertRaises(ValueError):
                a.marker(slot,bad)
        physical = self.slot("erase","physical")
        base = a.PREFIX+"InferWipe.Returned."
        reports = [axioms(base+"body"),axioms(base+"client")]
        a.marker(physical,[supply([],base+"checked"), *reports])
        with self.assertRaises(ValueError):
            a.marker(physical,[supply([],base+"body"), *reports])

    def test_synthetic_search_record(self):
        slot = self.slot("erase","with-lemma")
        base = a.PREFIX+"InferWipe."
        discovery = ["auxiliary discovery 1 congruence=0 { shape := { head := `List.foldl, "
                     "constructor := `List.foldl.eq_2, major := 4, accum := 3, shared := [] }, "
                     "generalize := [], side := Theseus.Framework.Auxiliary.Orientation.after }",
                     "∀ (input acc0 : List Int), List.foldl (fun ys x => v :: ys) acc0 input = "
                     "List.replicate input.length v ++ acc0",
                     "constructor and rewrite trace [step, List.foldl.eq_2, tailIH, List.length_cons, "
                     "List.replicate_succ', List.append_assoc]",
                     "discarded [(0, normal forms differ acc0 = acc0 ++ List.replicate [].length v after [List.foldl.eq_1])]", "unused successes []",
                     "limits { conjectures := 24, rewrites := 64, depth := 5 } cut=none raw heartbeats 123"]
        lines = [*discovery, '{"root":"Theseus.Tests.InferWipe.assistedBody","residuals":[]}',
                 axioms(base+"helper","propext"),axioms(base+"assistedBody"),axioms(base+"assistedMain")]
        self.assertEqual(a.marker(slot,lines)["helper"]["winner"],1)
        for old, new in [("discovery 1","replay 1"),("tailIH","fake"),("major := 4","major := 3"),("(0,","(1,"),
                         ("successes []","successes [2]"),("none","some"),("123","2000000001")]:
            with self.assertRaises(ValueError):
                a.marker(slot,[x.replace(old,new) for x in lines])

    def test_intermediate_reports(self):
        lines = [axioms(a.PREFIX+"InferWipe.Returned."+r) for r in
                 ("exactResult","wrongGeneration","overlap")]
        a.check_report("LinkedResult",lines)
        a.check_report("NumericCheck",[])
        for target, reported in [("LinkedCells",lines),("LinkedResult",lines[::-1]),
                                 ("LinkedResult",lines[:2]),("NumericCheck",lines)]:
            with self.assertRaises(ValueError):
                a.check_report(target,reported)

    def test_charges(self):
        names = ["support","compile-Method","compile-NumericInput","compile-Witness","compile-NumericCheck",
                 "objects","closure","replay","fresh","fresh-input"]
        rows = [(name,dict(startNs=i*8+1,endNs=i*8+5,userUs=i+1,systemUs=1,peakKiB=i+10))
                for i,name in enumerate(names)]
        report = a.summarize(rows,1,81)
        self.assertEqual(report["otherNs"],40)
        for i,bucket in enumerate(["prerequisite","application","controlSupport","audit"],2):
            self.assertEqual(report["stages"][bucket]["userUs"],i)
        with self.assertRaises(ValueError):
            a.summarize(rows[:-1],1,81)


if __name__ == "__main__":
    unittest.main()
