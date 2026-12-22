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
import b1_composition_law as a

FAKE = dict(roots=["/synthetic/lib"],tools={k:dict(path="/synthetic/bin/"+k)
            for k in ("lean","checker","importer","lake","clang")})


def logs(texts,site,arm):
    result = {}
    for mod,src in texts.items():
        lines = a.marks(site,arm) if mod==a.AUDIT else []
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
        self.assertEqual(len({j["output"] for j in jobs.values()}),12)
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
        next(row for row in wrong["rows"] if row["id"]=="composition-law")["charge"].pop()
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
            self.assertEqual(case["native"],{})
            self.assertEqual([m for m in case["order"] if m in texts],list(texts))
            self.assertTrue(a.paths(site) <= set(files))
            self.assertEqual(set(case["graph"]) & set(a.NATIVE),set(a.selected(site)))
            self.assertFalse(set(case["graph"]) & a.PRIOR)
            self.assertTrue(a.LATE.isdisjoint(case["order"][:case["order"].index(a.INPUT)]))
            self.assertEqual(slot["controls"],list(self.proc.controls(slot)))
            self.assertEqual(list(self.proc.endpoints(slot)),slot["replay"])

    def test_pins(self):
        self.assertEqual(set(self.proc.sources(list(self.slots.values()))),
                         {f for _,_,files in self.items.values() for f in files})
        for path,site in [
            (a.TEST+"CompositionExamples.lean","failed-body"),
            (a.TEST+"InteractionCleanupFill.lean","growth"),
            ("Theseus/Library/Guard/Recovered.lean","recover"),
            ("examples/library/member_failure.cpp","failed-child"),
        ]:
            with patch.dict(a.PINS,{path:"0"*64}),self.assertRaises(ValueError):
                slot = next(s for s in self.slots.values() if s["case"]==site)
                self.proc.recipe(HERE,slot,self.deps)

    def test_same_cuts(self):
        for site in self.proc.SITES:
            active,statements,controls = set(),set(),set()
            for arm in self.proc.ARMS:
                texts,case,_ = self.items[site,arm]
                src = texts[a.INPUT]
                active.add(src)
                controls.add(texts[a.CTRL])
                needle = "theorem "+a.roles(site,arm)["cleanup"][0].split(".")[-1]+" "
                offset = src.index(needle)
                statements.add(src[offset:src.index(":= by",offset)])
                for root in a.flatten(a.roles(site,arm))+a.flatten(a.controls(site)):
                    self.assertIn("``"+root,texts[a.AUDIT])
                if site in a.FAIL:
                    self.assertEqual("apply Release.abort" in src,arm==a.DIRECT)
                    self.assertEqual("apply closeLayer" in src,arm!=a.DIRECT)
                    self.assertEqual("compose_sweep" in src,arm==a.DERIVED)
                    self.assertEqual("case head => compose_leaf" in src,arm!=a.DERIVED)
                elif site=="growth":
                    self.assertIn("joined order next start (cut 0).path",src)
                    self.assertEqual("dispatch p" in src,arm==a.DIRECT)
                    self.assertEqual("Framework.Retirement.raised" in src,arm!=a.DIRECT)
                    self.assertEqual("apply Staged.resume" in src,arm==a.DERIVED)
                    self.assertIn("GrowthCases",texts[a.AUDIT])
                else:
                    self.assertIn("Activation.thenAct pair.act next",src)
                    self.assertEqual("left.act.bind" in src,arm==a.DIRECT)
                    self.assertEqual("left.bind right" in src,arm==a.EXPLICIT)
                    self.assertEqual("queue.replay" in src,arm==a.DERIVED)
            self.assertEqual((len(active),len(statements),len(controls)),(3,1,1))

    def test_closure(self):
        for (site,arm),(texts,case,_) in self.items.items():
            for bad in (a.CTRL,"CompositionExamples"):
                broken = deepcopy(case)
                if bad==a.CTRL:
                    broken["graph"][a.INPUT]["imports"].append(bad)
                else:
                    broken["graph"][bad] = self.deps[0][bad]
                with self.assertRaises(ValueError):
                    a.boundary(site,broken)
            other = "recover" if site!="recover" else "growth"
            with self.assertRaises(ValueError):
                a.boundary(other,case)

    def test_reports(self):
        for slot in self.slots.values():
            site,arm = slot["case"],slot["arm"]
            texts,case,_ = self.items[site,arm]
            positive = logs(texts,site,arm)
            good = {m:positive.get(m,"") for m in case["order"]}
            self.assertEqual(self.proc.reports(case,slot,texts,good)["review"],a.marks(site,arm))
            for mod,log in [(a.INPUT,good[a.INPUT].replace("[propext]","[unfair]")),
                            (a.AUDIT,"\n".join(a.marks(site,arm)[1:])),
                            (a.AUDIT,good[a.AUDIT].replace(site,"stale")),
                            (a.CTRL,""),(a.CTRL,good[a.CTRL]+good[a.CTRL]),
                            (a.CTRL,good[a.CTRL].replace("lostOwner","otherClaim"))]:
                with self.assertRaises(ValueError):
                    self.proc.reports(case,slot,texts,{**good,mod:log})

    def test_price(self):
        for slot in self.slots.values():
            texts,case,files = self.items[slot["case"],slot["arm"]]
            fake = dict(generated={m:a.n.lex(text,".lean") for m,text in texts.items()},
                        translated={},generatedBytes={},wholeFiles={f:1 for f in files})
            bill = self.proc.prices(case,slot,texts,fake)
            self.assertEqual(bill["allTokens"],sum(fake["generated"].values())+len(files))
            parts = list(bill["withinApplication"].values())
            self.assertEqual(sum(x["tokens"] for x in parts),fake["generated"][a.INPUT])
            self.assertEqual(parts[0]["startByte"],0)
            self.assertEqual(parts[-1]["endByte"],len(texts[a.INPUT].encode()))
            self.assertEqual([x["endByte"] for x in parts[:-1]],[x["startByte"] for x in parts[1:]])
            with self.assertRaises(ValueError):
                fake["generated"][a.INPUT] += 1
                self.proc.prices(case,slot,texts,fake)


if __name__=="__main__":
    unittest.main()
