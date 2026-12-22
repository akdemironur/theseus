"""Synthetic owner, proof and charge controls using public syntax only."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent


def no_process(event, _):
    if event in {"subprocess.Popen", "os.system", "os.fork", "os.exec", "os.posix_spawn", "socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(no_process)
sys.path.insert(0, str(HERE))
import b1_infer as a

SYSTEM = dict(roots=["/fake/lean"], tools={n:dict(path="/fake/bin/"+n)
              for n in ("lean","checker","lake","clang","importer")})


class Numeric(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = json.loads((a.ROOT/a.BASE/"matrix/plan.json").read_bytes())
        cls.matrix = {**raw, "rows":[r for r in raw["rows"] if r["id"] in ("candidate","infer")]}
        cls.slots = a.rows(cls.matrix)

    def slot(self, site, arm):
        found, = [s for s in self.slots.values() if s["case"]==site and s["arm"]==arm]
        return found

    def project(self, slots=None, routes=None, include_numeric=True):
        with patch.object(a, "location", return_value=None), patch.object(a, "environment", return_value=SYSTEM), \
             patch.object(a.cov, "policies", return_value=(None,self.matrix,None)):
            return a.project(HERE, dict(commit="e"*40), slots or self.slots, routes, include_numeric=include_numeric)

    def test_scope(self):
        candidates, partial = self.project(include_numeric=False)
        self.assertEqual(len(candidates),30)
        self.assertEqual(len(partial),48)
        self.assertEqual({self.slots[k]["row"] for k in candidates},{"candidate"})
        jobs, gaps = self.project()
        self.assertEqual(len(jobs),66)
        self.assertEqual(len(gaps),12)
        self.assertEqual({self.slots[k]["arm"] for k in gaps}, {"physical","with-lemma"})
        self.assertEqual(sum(self.slots[k]["row"]=="candidate" for k in jobs),30)
        self.assertEqual(len({a.key(j["argv"]) for j in jobs.values()}),66)
        for k,j in jobs.items():
            self.assertEqual(j["keys"],[k])
            self.assertEqual(j["policy"],a.key([dict(policy=a.key(self.slots[k]),lane="serial",revision="e"*40)]))
            self.assertEqual(j["env"]["LEAN_NUM_THREADS"],"1")
        extra = next(s for s in a.cov.slots(self.matrix, ["infer"]) if s["protocol"]=="paired")
        _,gaps = self.project(dict(self.slots, **{"slot/"+extra["slot"]:extra}))
        self.assertEqual(len(gaps),13)

    def test_changed_arms(self):
        jobs,_ = self.project()
        routes = {k:dict(command=a.key(j),ordinal=0,output=j["output"],wave=i)
                  for i,(k,j) in enumerate(jobs.items(),1)}
        self.assertEqual(self.project(routes=routes)[0],jobs)
        first, second = list(routes)[:2]
        for field, value in [("ordinal",1),("command",a.key({})),("wave",1),("output",routes[first]["output"])]:
            bad = deepcopy(routes)
            bad[second][field] = value
            with self.assertRaises(ValueError):
                self.project(routes=bad)
        for field in ("replay","controls"):
            bad = deepcopy(self.slots)
            bad[first][field].pop()
            with self.assertRaises(ValueError):
                self.project(slots=bad)

    def test_public_sources(self):
        jobs,_ = self.project()
        for k,job in jobs.items():
            slot = self.slots[k]
            text, audit = a.application(slot), a.audit(slot)
            self.assertNotIn(".automatic",text)
            self.assertNotIn(".template",text)
            self.assertIn("checkModules",audit)
            self.assertIn("Kernel.isDefEqGuarded",audit)
            self.assertIn("checkPass env [``NumericInput.application]",audit)
            if slot["arm"] in a.METHOD:
                self.assertIn("accepted found",text)
                self.assertIn("." + a.METHOD[slot["arm"]] + " = .ok",text)
                self.assertIn(".unknownFuel",audit)
                self.assertNotIn("unknownFuel",text)
                self.assertNotIn("RemoveMode",text)
            elif slot["arm"] == "explicit":
                self.assertIn("manualDrop",text)
                self.assertNotIn("Templates.direct",text)
            elif slot["arm"] == "templates":
                self.assertIn("Templates.direct",text)
            else:
                self.assertIn(a.NUMERIC[slot["arm"]][0],text)
        # Only static public source traversal, no installed tools or objects.
        for site in a.CASES:
            for arm in ("explicit", "deletion"):
                s = self.slot(site,arm)
                j = jobs["slot/"+s["slot"]]
                folder = HERE/j["output"]
                texts,graph = a.design(folder,s)
                self.assertEqual(set(texts),{a.MEASURED,a.AUDIT})
                self.assertIn("Theseus/Library/Search/Library.lean", a.inputs(graph))
                self.assertIn("Theseus/Library/IntList/Library.lean", a.inputs(graph))
                self.assertIn("tests/framework/synthesis/Template"+site.capitalize()+".lean",a.inputs(graph))
                self.assertEqual("RemoveMode" in graph["graph"],arm=="explicit")
                self.assertNotIn("RemoveSites",graph["order"])
                steps = list(a.steps(folder,dict(case=graph,system=SYSTEM)))
                anchor, = [q for q in steps if q["name"]=="compile-NumericInput"]
                self.assertEqual([anchor["argv"],anchor["env"]],[j["argv"],j["env"]])
                self.assertEqual([s["name"] for s in steps[-3:]],["replay","fresh","fresh-input"])
                self.assertEqual({s["name"] for s in steps if s["name"].startswith("read-")},
                                 {"read-StrideSource","read-Program","read-RecurrenceSource"})

    def test_candidate_sources(self):
        group = [s for s in self.slots.values() if s["row"] == "candidate"]
        sources = a.candidate_sources(group)
        self.assertIn("examples/library/int_list.hpp",sources)
        self.assertIn("scripts/framework_measure.py",sources)
        self.assertIn(a.SELF,sources)
        self.assertTrue(all((a.ROOT/p).is_file() and not Path(p).is_absolute() for p in sources))
        with self.assertRaises(ValueError):
            a.candidate_sources(group[1:])
        with patch.object(a,"application",side_effect=lambda s: "import Wrong\n" if s["arm"] == "widening" else "import TemplateStride\n"):
            with self.assertRaisesRegex(ValueError,"method imports"):
                a.candidate_sources(group)

    def test_candidate_reference(self):
        for site, (_,d,fee,_) in a.CASES.items():
            for arm in a.METHOD:
                predicates = a.facts(site,arm)
                self.assertIn(f".cap {d-1}", predicates)
                self.assertIn(f".stride {d}", predicates)
                self.assertIn(f".slots {fee}", predicates)
                # Enumerate the implication examples independently.
                triples = [(x,y,z) for x in range(5) for y in range(5) for z in range(5)
                           if d <= 1+x and d == y and fee == z and d > x]
                self.assertEqual(triples, [(d-1,d,fee)])
                upper = 0
                for n in range(1,8):
                    upper += d
                    if n in (2,4):
                        upper = max(upper,2*n*d)
                self.assertIn(f".finite {upper}",a.audit(self.slot(site,arm)))

    def test_trace_binding(self):
        name = a.NS+".application"
        correct = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        def trace(goals):
            return json.dumps(dict(root=name,residuals=goals),separators=(",",":"))
        s = self.slot("scan","no-fields")
        terms = ["Initial (Fields (profile Loop.scan))","Preserve (profile Loop.scan) (Fields (profile Loop.scan))"]
        self.assertEqual(a.marker(s,[trace(terms),correct]),terms)
        for wrong in [[trace(terms[::-1]),correct],[trace([]),correct],[correct,correct],
                      [trace(terms),correct,correct],[trace(terms),correct.replace("Quot.sound","bad")],
                      [trace(terms).replace("scan","checksum"),correct],
                      [trace(terms).replace("Fields","Cap"),correct],
                      [trace(terms + ["extra"]), correct], [trace([terms[0]+" → False",terms[1]]),correct]]:
            with self.assertRaises(ValueError):
                a.marker(s,wrong)

    def test_child_intervals(self):
        ev = dict(startNs=1,endNs=4,exit=0,userUs=1,systemUs=0,peakKiB=12)
        step = dict(name="read-Program",output="/fake/Program.lean",argv=["fake"])
        with TemporaryDirectory() as d:
            path = Path(d)/"empty.log"
            path.write_bytes(b"")
            r = a.stage_row(step,path,ev,1,4,"pin")
            self.assertEqual(r["before"],r["after"])
            for field, value in [("exit",1),("exit",False),("startNs",0),("endNs",5),
                                 ("peakKiB",7*1024**2),("userUs",None)]:
                with self.assertRaises(ValueError):
                    a.stage_row(step,path,dict(ev,**{field:value}),1,4,"pin")
            with self.assertRaises(ValueError):
                a.stage_row(step,path,ev,1,4,None)
        charges = [(s,dict(ev,startNs=1+i*10,endNs=4+i*10))
                   for i,s in enumerate(["compile-NumericInput","compile-NumericCheck","replay","fresh","fresh-input"])]
        totals = a.summarize(charges,1,51)
        self.assertEqual(totals["otherNs"],35)
        self.assertEqual(totals["stages"]["application"]["wallNs"],3)
        self.assertEqual(totals["stages"]["replay"]["wallNs"],9)
        with self.assertRaises(ValueError):
            a.summarize(charges[:-1],1,51)


    def test_synthetic_envelope(self):
        """Exercise publication and independent reconstruction, with proof verification stubbed."""
        slot = self.slot("stride","deletion")
        target = "compile-" + a.MEASURED
        phases = [target,"compile-" + a.AUDIT,"replay","fresh","fresh-input"]
        with TemporaryDirectory() as d:
            root = Path(d)
            job = a.command(root,dict(commit="e"*40),slot,SYSTEM)
            out = root/job["output"]
            ctx = dict(case=dict(order=[a.MEASURED,a.AUDIT]),system=SYSTEM,pins={})
            texts = {a.MEASURED:"fixture",a.AUDIT:"audit"}
            def steps(folder, ctx):
                for name in phases:
                    yield dict(name=name,argv=job["argv"] if name==target else [name],env=job["env"],output=None)
            def invoke(step, stream):
                if step["name"] == target:
                    stream.write(f"'{a.NS}.application' depends on axioms: [propext, Classical.choice, Quot.sound]\n".encode())
                if step["name"] == "fresh-input":
                    stream.write(b"replaying NumericInput with --fresh\n")
                return dict(exit=0,userUs=1,systemUs=1,peakKiB=100)
            fake = dict(checked=ctx["case"]["order"],fresh=True)
            with patch.object(a,"setup",return_value=(out,texts,ctx)), \
                 patch.object(a.replay,"stage",return_value=None), \
                 patch.object(a.replay,"verify",return_value=fake), \
                 patch.object(a,"steps",side_effect=steps), \
                 patch.object(a,"costs",return_value={}):
                args = (root,{},slot,job,"3"*64)
                before = a.produce(*args,invoke,clock=iter(range(1,100)).__next__)
                result = a.check(*args,before)
                self.assertFalse(result["acceptance"])
                self.assertEqual(result["newBodyCredits"],0)
                self.assertEqual(result["elapsed"]["stages"]["replay"]["commands"],3)
                with self.assertRaises(FileExistsError):
                    a.produce(*args,invoke)
                with self.assertRaises(ValueError):
                    a.check(*args,dict(before,sha256="0"*64))
                with self.assertRaises(ValueError):
                    a.check(*args,dict(before,endNs=2))
                p = out/(a.MEASURED+".lean")
                p.write_text("substitution")
                with self.assertRaisesRegex(ValueError,"input drift"):
                    a.check(*args,before)
                p.write_text(texts[a.MEASURED])
                (out/"fresh-input.log").write_text("replaying another with --fresh\n")
                with self.assertRaisesRegex(ValueError,"child receipt"):
                    a.check(*args,before)

    def test_failure(self):
        s = self.slot("reverse","templates")
        with TemporaryDirectory() as d:
            root = Path(d)
            job = a.command(root,dict(commit="a"*40),s,SYSTEM)
            out = root/job["output"]
            ctx = dict(case={},system=SYSTEM,pins={})
            with patch.object(a,"setup",return_value=(out,{},ctx)),\
                 patch.object(a.replay,"stage",return_value=None),\
                 patch.object(a,"steps",return_value=[dict(name="fixture",output=None)]):
                def bad(_,stream):
                    stream.write(b"deliberate failure")
                    return dict(exit=1,userUs=1,systemUs=0,peakKiB=10)
                with self.assertRaisesRegex(ValueError,"child exit"):
                    a.produce(root,{},s,job,"5"*64,bad)
                self.assertFalse((out/"receipt.json").exists())
                self.assertEqual(json.loads((out/"failed.json").read_bytes())["pending"],"fixture")


if __name__ == "__main__":
    unittest.main()
