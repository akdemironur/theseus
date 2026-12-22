"""Static recipes and invented receipts. No child or external verifier."""
import json
import re
import sys
import unittest
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch


def forbid(event,_):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(forbid)
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE),str(Path.cwd()/"verification/deterministic")]
import b1_adapter as a

FAKE = dict(roots=["/synthetic/lib"],tools={k:dict(path="/synthetic/bin/"+k)
            for k in ("lean","checker","importer","lake","clang")})


def logs(texts,site,arm):
    result = {}
    for mod,src in texts.items():
        lines = []
        if mod==a.CTRL:
            head = a.public_spec(site)[2]
            lines += ["adapter missing "+head+" 0","adapter ambiguous "+head+" 2"]
        if mod==a.AUDIT:
            lines += ["rejected "+root+" via "+denied for root,denied in a.rejections(site)]
            lines.append(a.event(site,arm))
        lines += ["'"+name+"' depends on axioms: [propext]" for name in
                  re.findall(r"^#print axioms (\S+)$",src,re.M)]
        result[mod] = "".join(line+"\n" for line in lines)
    return result


class Projection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.proc = a.assign
        cls.matrix = json.loads((a.ROOT/a.b.BASE/"matrix/plan.json").read_text())
        cls.slots = cls.proc.base_slots(cls.matrix)
        cls.deps = cls.proc.support()
        cls.items = {(slot["case"],slot["arm"]):cls.proc.recipe(HERE,slot,cls.deps)
                     for slot in cls.slots.values()}

    def proposals(self,slots=None,routes=None):
        return self.proc.proposals(HERE,{"commit":"a"*40},slots or self.slots,routes,self.matrix,FAKE)

    def test_positions(self):
        jobs,missing = self.proposals()
        self.assertFalse(missing)
        self.assertEqual(list(jobs),list(self.slots))
        self.assertEqual(len({j["output"] for j in jobs.values()}),15)
        actual = {k:dict(command=a.b.key(j),output=j["output"],ordinal=0,wave=i)
                  for i,(k,j) in enumerate(jobs.items(),1)}
        self.assertEqual(self.proposals(routes=actual)[0],jobs)
        f,s = list(jobs)[:2]
        for col in ("ordinal","wave","output","command"):
            wrong = deepcopy(actual)
            wrong[s][col] = 1 if col=="ordinal" else actual[f][col]
            with self.assertRaises(ValueError):
                self.proposals(routes=wrong)
        wrong = deepcopy(self.slots)
        wrong[s]["controls"].pop()
        with self.assertRaises(ValueError):
            self.proposals(wrong)
        with self.assertRaises(ValueError):
            self.proposals(dict(reversed(self.slots.items())))
        wrong = deepcopy(self.matrix)
        next(row for row in wrong["rows"] if row["id"]=="adapter")["charge"].pop()
        with self.assertRaises(ValueError):
            self.proc.base_slots(wrong)
        extra = dict(self.slots,more=dict(self.slots[f],protocol="paired"))
        self.assertIn("more",self.proposals(extra)[1])

    def test_stages(self):
        for key,job in self.proposals()[0].items():
            slot = self.slots[key]
            site = slot["case"]
            folder = HERE/job["output"]
            texts,case,files = self.proc.recipe(folder,slot,self.deps)
            stages = list(self.proc.steps(folder,dict(case=case,system=FAKE,limits=self.proc.LIMITS)))
            rows = {s["name"]:s for s in stages}
            self.assertEqual(len(rows),len(stages))
            match = rows["compile-"+a.INPUT]
            self.assertEqual([match[k] for k in ("argv","env")],[job["argv"],job["env"]])
            self.assertEqual(rows["replay"]["argv"][2:],case["order"])
            self.assertEqual(rows["fresh"]["argv"][1:],["--fresh","-v",a.AUDIT])
            self.assertEqual(rows["fresh-input"]["argv"][1:],["--fresh","-v",a.INPUT])
            for m,unit in case["native"].items():
                write,read = (rows[tag+"-"+m]["argv"] for tag in ("write","read"))
                self.assertEqual(write,read+["--write"])
                self.assertEqual(read[4:],[ "--name",unit["definition"],*unit["flags"]])
                self.assertIn("--declarations",unit["flags"])
                self.assertLess(case["order"].index(m),case["order"].index(a.INPUT))
            if site=="candidate":
                self.assertEqual([case["native"][m]["files"][0] for m in ["EqualStep","EqualRefuse"]],
                                 ["examples/deterministic/step.cpp","examples/deterministic/refuse.cpp"])
                self.assertEqual(case["native"]["EqualA"]["files"][1],"tests/framework/pair/equal/accumulator.hpp")
            if site in a.LIBRARIES:
                self.assertEqual(len(a.tracked(site)),3)
                self.assertFalse(case["native"])
            self.assertEqual(list(texts),[m for m in case["order"] if m in texts])
            self.assertEqual(len(self.proc.controls(slot)),6)

    def test_pins(self):
        all_files = self.proc.sources(list(self.slots.values()))
        self.assertEqual(set(all_files),{p for _,_,files in self.items.values() for p in files})
        self.assertTrue(set(a.PINS)<=set(all_files))
        for path in [a.CLIENT+"OwnerInstall.lean",a.VIEWS+"QueueDescription.lean",
                     a.PACK+"A.json",a.PAIR+"equal/accumulator.hpp","examples/library/queue_b.cpp"]:
            with patch.dict(a.PINS,{path:"0"*64}), self.assertRaises(ValueError):
                self.proc.sources(list(self.slots.values()))

    def test_clients(self):
        for site in a.METHODS:
            signatures = set()
            for arm in self.proc.ARMS:
                texts,case,_ = self.items[site,arm]
                active = texts[a.INPUT]
                sigs = tuple(re.findall(r"^theorem ((?:verified|paid)[AB] : .+?) :=",active,re.M|re.S))
                self.assertEqual(len(sigs),2 if site in a.LIBRARIES else 4)
                signatures.add(sigs)
                for i in range(2):
                    self.assertIn(a.target(site,i),active)
                    for decl in a.required(site,arm,i):
                        self.assertIn("``"+decl,texts[a.AUDIT])
                self.assertEqual(arm==a.GENERATED,"adapter_pick pick" in active)
                self.assertIn("adapter_pick missing",texts[a.CTRL])
                self.assertIn("adapter_pick ambiguous",texts[a.CTRL])
                self.assertIn("theorem lostFrame",texts[a.CTRL])
                self.assertIn("theorem wrongCharge",texts[a.CTRL])
                self.assertIn("adapter_pick pick [offered]",texts[a.CTRL])
                self.assertNotIn(a.OLD[site],a.n.phases.closure(case["graph"],a.INPUT))
                self.assertIn(a.OLD[site],a.n.phases.closure(case["graph"],a.CTRL))
            self.assertEqual(len(signatures),1)
        for site in ["api-a","candidate"]:
            self.assertEqual(a.clients(site),["Accumulator.Client.step","Accumulator.Client.refuse"])
            self.assertIn("Accumulator.Comparison.derive",a.roles(site,a.GENERATED)["provider"])
        text = self.items["candidate",a.GENERATED][0][a.CTRL]
        self.assertIn("¬ Header.Linked Pair.a Pair.equalStep",text)
        self.assertIn("¬ Header.Linked Pair.equalA Pair.clientRefuseA",text)

    def test_boundary(self):
        for (site,arm),(texts,case,_) in self.items.items():
            wrong = deepcopy(case)
            wrong["graph"][a.OPENS[site].split()[0]]["imports"].append(a.OLD[site])
            with self.assertRaises(ValueError):
                a.boundaries(site,arm,texts,wrong)
            if site not in a.LIBRARIES:
                wrong = deepcopy(case)
                wrong["native"][next(iter(wrong["native"]))]["flags"].append("--bad")
                with self.assertRaises(ValueError):
                    a.boundaries(site,arm,texts,wrong)

    def test_raw(self):
        for (site,arm),(texts,case,_) in self.items.items():
            valid = logs(texts,site,arm)
            summary = a.reports(site,arm,texts,valid)
            self.assertTrue(summary["reports"][a.INPUT])
            for m in (a.CTRL,a.AUDIT,a.INPUT):
                wrong = dict(valid)
                wrong[m] = "\n".join(wrong[m].splitlines()[1:])
                with self.assertRaises(ValueError):
                    a.reports(site,arm,texts,wrong)
            for m,x,y in [(a.INPUT,"propext","sorryAx"),(a.CTRL,"ambiguous","other"),
                          (a.AUDIT,a.PRIOR[site],"Other.stale")]:
                wrong = dict(valid)
                wrong[m] = wrong[m].replace(x,y)
                with self.assertRaises(ValueError):
                    a.reports(site,arm,texts,wrong)

    def test_prices(self):
        for (site,arm),(texts,case,_) in self.items.items():
            paths = a.b.original_inputs(case,texts) | a.source_inventory(site,arm,case)
            costs = {p:1 for p in paths}
            for p in a.SLICES[site]:
                if p in costs:
                    costs[p] = a.n.lex(a.read(p),".lean")
            raw = dict(generatedBytes={},translated={m:4 for m in case["native"]},wholeFiles=costs,
                       generated={m:a.n.lex(v,".lean") for m,v in texts.items()})
            rec = a.price(site,arm,case,texts,raw)["withinApplication"]
            for key in ("links","methods"):
                for row in rec[key]["orders"]:
                    self.assertEqual(row["union"],sum(rec["closures"].values()))
                    self.assertEqual(row["union"],row["firstTotal"]+row["increment"])
                    self.assertGreater(row["increment"],0)
            raw["generated"][a.INPUT] += 1
            with self.assertRaises(ValueError):
                a.price(site,arm,case,texts,raw)


if __name__=="__main__":
    unittest.main()
