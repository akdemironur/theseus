"""Process-free checks of the public source, controller and synthetic observations."""
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch
import json
import re
import sys
import unittest


def forbid(event, _):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(forbid)
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_lemma as a

FAKE = dict(roots=["/fake/lib"], tools={tool:dict(path="/fake/bin/"+tool)
            for tool in "lean checker lake clang importer".split()})


def report(slot):
    return f"'{a.ns(slot)+a.names(slot)[2]}' depends on axioms: [propext, Classical.choice, Quot.sound]"


class Lemma(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix = json.loads((a.ROOT/a.BASE/"matrix/plan.json").read_text())
        cls.slots = a.base_slots(cls.matrix)
        cls.series = list(cls.slots.values())
        cls.support = a.links.support()

    def proposals(self, slots=None, routes=None):
        return a.proposals(HERE,{"commit":"a"*40}, slots or self.slots, routes,self.matrix,FAKE)

    def test_roster(self):
        jobs, missing = self.proposals()
        self.assertEqual(list(jobs), list(self.slots))
        self.assertEqual(len({job["output"] for job in jobs.values()}), 9)
        self.assertEqual(missing, {})
        routes = {k:dict(command=a.key(j), ordinal=0, wave=i, output=j["output"])
                  for i,(k,j) in enumerate(jobs.items(),1)}
        self.assertEqual(self.proposals(routes=routes)[0], jobs)
        left,right = list(jobs)[:2]
        for field in ("command", "ordinal", "output", "wave"):
            bad = deepcopy(routes)
            bad[right][field] = 1 if field=="ordinal" else bad[left][field]
            with self.assertRaises(ValueError):
                self.proposals(routes=bad)
        for field in ("controls","replay","input","lane","policy","trial"):
            bad = deepcopy(self.slots)
            bad[left][field] = []
            with self.assertRaises(ValueError):
                self.proposals(bad)
        extra = dict(self.slots,later=dict(self.series[0],protocol="paired"))
        self.assertIn("later",self.proposals(extra)[1])
        with self.assertRaises(ValueError):
            self.proposals(dict(reversed(list(self.slots.items()))))
        with self.assertRaises(ValueError):
            a.sources(self.series[:-1])

    def test_reachable_sources_and_charges(self):
        files = set()
        jobs = self.proposals()[0]
        for slot in self.series:
            job = jobs["slot/"+slot["slot"]]
            folder = HERE/job["output"]
            texts,case = a.design(folder,slot,self.support)
            inputs = a.inputs(case,slot,texts)
            files.update(inputs)
            for f in inputs:
                self.assertFalse(Path(f).is_absolute())
                self.assertTrue((a.ROOT/f if f!=a.SELF else HERE/"b1_lemma.py").is_file(), f)
            order = case["order"]
            self.assertEqual(order[-1],a.AUDIT)
            self.assertLess(order.index(a.MEASURED),order.index("LemmaReject"))
            if slot["case"]=="erase":
                self.assertLess(order.index("LemmaCommon"), order.index(a.MEASURED))
                self.assertGreater(order.index("ConditionsLoop"),order.index(a.MEASURED))
            else:
                self.assertIn("ChainCompareCaller",order)
            tasks = list(a.steps(folder, dict(case=case,system=FAKE)))
            one, = [s for s in tasks if s["name"]=="compile-NumericInput"]
            self.assertEqual((one["argv"],one["env"]),(job["argv"],job["env"]))
            self.assertEqual([s["name"] for s in tasks[-3:]],["replay","fresh","fresh-input"])
            counted = {f:1 for f in inputs if f.endswith((".py",".lean",".cpp",".hpp"))}
            prices = a.partitions(case,texts,slot,dict(wholeFiles=counted))
            parts = [k for group in prices["active"].values() for k in group]
            self.assertCountEqual(parts+list(prices["archiveOnly"])+list(prices["toolRoster"]),list(counted))
            self.assertEqual(set(prices["projectionRoles"]),set(texts))
            self.assertFalse(set(parts).intersection(a.archives(slot)))
        self.assertEqual(a.sources(self.series),sorted(files))

    def test_separation(self):
        for slot in self.series:
            body,ctrl,check = a.application(slot),a.controls(slot),a.audit(slot)
            law, op, root = a.names(slot)
            self.assertEqual(list(a.endpoints(slot)),slot["replay"])
            for name in (law,op,root):
                self.assertIn("theorem "+name+" :",body)
                self.assertIn("``"+name,check)
            for other in set(a.ARMS)-{slot["arm"]}:
                sibling = a.names(dict(slot,arm=other))[0]
                self.assertNotIn("theorem "+sibling+" :",body)
                self.assertIn("`"+a.ns(slot)+sibling,check)
            self.assertEqual(re.findall(r"^#print axioms (\S+)$",body,re.M),[a.ns(slot)+root])
            self.assertNotIn("LemmaReject",body)
            self.assertNotIn("ConditionsLoop",body)
            self.assertIn("Kernel.isDefEqGuarded",check)
            self.assertIn("checkModules env [`NumericInput]",check)
            self.assertIn("checkModules env [`LemmaReject]",check)
            self.assertIn('reason == "rewrite cycle"',ctrl)
            self.assertIn("used == [``List.foldl_append,``join]",ctrl)
            if slot["arm"]=="generated":
                self.assertEqual(body.count("  cpp_aux\n"),1)
                self.assertIn("``List.rec",check)
            if slot["arm"]=="public-lookup":
                self.assertIn("fail_if_success cpp_aux_lookup",body)
                self.assertIn("List.foldl_flip_cons_eq_append",body)
                if slot["case"]!="erase":
                    self.assertIn("induction xs generalizing b ys",body)
                    self.assertIn("``asFold",check)
            if slot["case"]=="erase":
                for name in ("wrongOrientation","spurious","wrongInduction","bounded","exactResult"):
                    self.assertIn("theorem "+name,ctrl)
                self.assertIn("VerifiedMain.only "+root,ctrl)
                self.assertIn("exact "+law+" v xs",ctrl)
                self.assertIn("theorem caller",a.common())
                self.assertNotIn("theorem "+law+" :",a.common())
            else:
                for name in ("base","step","support","repeatedChild","strict","rejectSpecialization"):
                    self.assertIn("theorem "+name,ctrl)
                self.assertIn("exact "+law+" γ xs b",ctrl)
                self.assertIn("fail_if_success cpp_aux_replay 2",ctrl)
                self.assertEqual(":= splitCall" in body,slot["case"]=="checksum")
                self.assertEqual(":= caller" in body,slot["case"]=="reverse")

    def test_mismatched_roots_and_graph(self):
        for m in a.PINS:
            with patch.dict(a.PINS,{m:"0"*64}):
                with self.assertRaises(ValueError):
                    for slot in self.series:
                        a.design(HERE,slot,self.support)
        for name in ("ChainCompareSearch","ConditionsLoop","ChainCompareRun","ChainCompareAudit"):
            graph,native = deepcopy(self.support)
            graph["ChainCompareCaller"]["imports"].append(name)
            with self.assertRaises(ValueError):
                a.design(HERE,self.series[-1],(graph,native))
        with self.assertRaises(ValueError):
            a.replace("one one","one","change")

    def test_reports(self):
        for slot in self.series:
            if slot["arm"]!="generated":
                row = a.marker(slot,[report(slot)])
                self.assertEqual(bool(row["lookupFallback"]),slot["arm"]=="public-lookup")
                self.assertIsNone(row["helper"])
            else:
                with self.assertRaises(ValueError):
                    a.marker(slot,[report(slot)])
            for lines in ([],["unexpected",report(slot)],[report(slot)+" other"]):
                with self.assertRaises(ValueError):
                    a.marker(slot,lines)
        cycle = ["lemma controls checked rewrite cycle"]
        lookup = ["auxiliary public reuse [List.reverse_cons, List.foldl_append]"]
        for m,lines in (("LemmaCommon",lookup),("LemmaReject",cycle),("NumericCheck",[])):
            a.check_report(m,lines)
            with self.assertRaises(ValueError):
                a.check_report(m,lines+["unexpected"])
        with self.assertRaises(ValueError):
            a.check_report("LemmaReject",[])

    def test_search_mutations(self):
        slot = self.series[2]
        # Synthetic example under the same reviewed term and trace hash as linked erase.
        lines = ["auxiliary discovery 1 congruence=0 { shape := { head := `List.foldl, "
                 "constructor := `List.foldl.eq_2, major := 4, accum := 3, shared := [] }, "
                 "generalize := [], side := Theseus.Framework.Auxiliary.Orientation.after }",
                 "∀ (input acc0 : List Int), List.foldl (fun ys x => v :: ys) acc0 input = "
                 "List.replicate input.length v ++ acc0",
                 "constructor and rewrite trace [step, List.foldl.eq_2, tailIH, List.length_cons, "
                 "List.replicate_succ', List.append_assoc]",
                 "discarded [(0, normal forms differ acc0 = acc0 ++ List.replicate [].length v after [List.foldl.eq_1])]",
                 "unused successes []",
                 "limits { conjectures := 24, rewrites := 64, depth := 5 } cut=none raw heartbeats 123",report(slot)]
        self.assertEqual(a.marker(slot,lines)["helper"]["winner"],1)
        for old,new in [("discovery","replay"),("tailIH","fake"),("discarded [(0","discarded [(2"),
                        ("123","2000000001"),("acc0","earlier"),("successes []","successes [3]")]:
            with self.assertRaises(ValueError):
                a.marker(slot,[x.replace(old,new) for x in lines])
        for other in [self.series[0],self.series[5],self.series[8]]:
            with self.assertRaises(ValueError):
                a.marker(other,[*lines[:-1],report(other)])


if __name__=="__main__":
    unittest.main()
