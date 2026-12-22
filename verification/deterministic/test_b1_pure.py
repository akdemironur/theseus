"""Purely static projection inspection and in-memory evidence mutations."""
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
import b1_pure as a
import b1_projection as p

FAKE = dict(roots=["/fake/lib"],tools={tool:dict(path="/fake/bin/"+tool)
            for tool in "lean checker lake clang importer".split()})
SRC = {"commit":"a"*40}
R = a.runner


def trace(item):
    owner,kind,count,attempts=item
    return {"declaration":owner,"nodes":23,"inputs":count,"rank":len(attempts),
            "kind":a.FW+"Dispatch.Kind."+kind,
            "attempts":[a.FW+"Dispatch.Route."+route for route in attempts]}


def synthetic(slot,texts):
    def reports(m,rows):
        info = ["pure "+json.dumps(trace(item),sort_keys=True,separators=(",",":")) for item in rows]
        axioms = ["'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
                  for name in re.findall(r"^#print axioms (\S+)$",texts[m],re.M)]
        return "\n".join(info+axioms)+"\n"
    active = reports(a.MEASURED,a.traces(slot))
    controls = reports(a.CONTROL,[(a.NS+"DispatchControls.noGlobal","arithmetic",0,["linear"])])
    checks = "\n".join(["matched "+a.roots(slot)[2],"rejected "+a.NS+"Boundary.forwarded",
                        "rejected "+a.NS+"Boundary.wrong"])
    return {a.MEASURED:active,a.CONTROL:controls,a.AUDIT:checks}


class Pure(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix = json.loads((p.ROOT/p.BASE/"matrix/plan.json").read_text())
        cls.slots = R.base_slots(cls.matrix)
        cls.series = list(cls.slots.values())
        cls.deps = R.support()

    def proposals(self,slots=None,routes=None):
        return R.proposals(HERE,SRC,slots or self.slots,routes,self.matrix,FAKE)

    def test_roster(self):
        jobs,missing = self.proposals()
        self.assertEqual(missing,{})
        self.assertEqual(len({job["output"] for job in jobs.values()}),15)
        self.assertEqual(list(jobs),list(self.slots))
        routes = {k:dict(command=p.key(job),ordinal=0,wave=i,output=job["output"])
                  for i,(k,job) in enumerate(jobs.items(),1)}
        self.assertEqual(jobs,self.proposals(routes=routes)[0])
        first,second = list(jobs)[:2]
        for f in ("wave","ordinal","command","output"):
            drift = deepcopy(routes)
            drift[second][f] = 1 if f=="ordinal" else drift[first][f]
            with self.assertRaises(ValueError):
                self.proposals(routes=drift)
        for f in ("arm","trial","case","policy","lane","controls","replay","cohort","input","order"):
            drift = deepcopy(self.slots)
            drift[first][f] = []
            with self.assertRaises(ValueError):
                self.proposals(slots=drift)
        with self.assertRaises(ValueError):
            self.proposals(slots=dict(reversed(list(self.slots.items()))))
        with self.assertRaises(ValueError):
            R.sources(self.series[:-1])
        paired = dict(self.slots,extra=dict(self.series[-1],protocol="paired"))
        self.assertIn("extra",self.proposals(slots=paired)[1])
        with patch.dict(a.PINS,{a.DIR+"DispatchIntegral.lean":"f"*64}), self.assertRaises(ValueError):
            R.support()

    def test_operation_targets(self):
        counts = dict(queue=[0,2,0],reverse=[0,4,0],offset=[0,3,0],checksum=[0,12,0])
        counts["next-code"] = [0,1,0]
        boundaries = {}
        for slot in self.series:
            site,i = a.mode(slot)
            texts,case,files=R.recipe(HERE,slot,self.deps)
            body,negative,audit=texts.values()
            self.assertEqual(len(a.traces(slot)),counts[site][i])
            self.assertEqual(body.count("cpp_pure "),counts[site][i])
            self.assertNotIn("cpp_verify",body)
            self.assertNotIn("sorry",body+negative+audit)
            self.assertNotIn("\\n",body+negative+audit)
            self.assertEqual("turnPath" in body,site=="reverse" and i==2)
            self.assertEqual("Trace." in body,i==2 and site not in ("reverse","checksum"))
            self.assertIn(a.GOALS[site],negative)
            self.assertIn("theorem exactCut : Expected := @"+a.roots(slot)[2],negative)
            goal = negative.partition("abbrev Expected :")[2].partition("theorem exactCut")[0]
            self.assertEqual(boundaries.setdefault(site,goal),goal)
            self.assertIn("Meta.isDefEq",audit)
            self.assertIn("Boundary.replaced",audit)
            self.assertIn("depends on forbidden",audit)
            self.assertEqual(list(a.challenges(slot)),slot["controls"])
            for name in a.challenges(slot).values():
                self.assertIn(name,audit)
            for n in a.requirements(slot):
                self.assertIn("``"+n,audit)
            self.assertIn("checkModules env [`PureInput]",audit)
            self.assertIn("checkModules env [`PureReject]",audit)
            if site=="checksum":
                self.assertIn("site.statement = change.loop",body)
                self.assertIn("65535",goal)
                self.assertIn('integerOp .int "+"',negative)
            if site=="queue":
                self.assertIn("QueueVC",body)
                self.assertIn("Library.Queue.Source.pop_def",audit)
                self.assertIn("Library.Queue.Source.push_def",audit)
        self.assertEqual(len(boundaries),5)

    def test_graph_worker_and_prices(self):
        files, positive = set(),{}
        jobs = self.proposals()[0]
        paths = set(a.sources(self.series))
        raw = {f:p.n.lex((p.ROOT/f).read_text(),Path(f).suffix)
               for f in paths if f.endswith((".lean",".cpp",".hpp"))}
        for key, job in jobs.items():
            slot = self.slots[key]
            folder = HERE/job["output"]
            texts,case,inputs = R.recipe(folder,slot,self.deps)
            files.update(inputs)
            self.assertEqual([m for m in case["order"] if m in texts],list(texts))
            early = p.links.restrict(a.MEASURED,case["graph"],case["native"])["graph"]
            self.assertNotIn(a.CONTROL,early)
            self.assertFalse({a.FW+"PureHints",a.FW+"SaturateGraph","RecurrenceCases"}&set(early))
            self.assertEqual(a.FW+"DispatchMode" in early,slot["arm"]==a.DIRECTED)
            steps = list(R.steps(folder,dict(limits=R.LIMITS,system=FAKE,case=case)))
            commands = {s["name"]:s for s in steps}
            self.assertEqual(len(commands),len(steps))
            for f in ("env","argv"):
                self.assertEqual(commands["compile-PureInput"][f],job[f])
            self.assertEqual(commands["replay"]["argv"][2:],case["order"])
            self.assertEqual(commands["fresh-input"]["argv"][1:],["--fresh","-v","PureInput"])
            self.assertEqual(commands["fresh"]["argv"][1:],["--fresh","-v","PureAudit"])
            if slot["case"]=="checksum":
                self.assertIn("--declarations",commands["read-RecurrenceSource"]["argv"])
            totals = dict(wholeFiles={f:raw[f] for f in inputs if f in raw},
                          translated={m:1 for m in case["native"]},
                          generated={m:p.n.lex(t,".lean") for m,t in texts.items()},generatedBytes={})
            bill=R.prices(case,slot,texts,totals)
            positive.setdefault(slot["case"],[]).append(bill["tokens"]["application"])
            self.assertGreater(bill["tokens"]["prebuilt"],bill["tokens"]["application"])
            self.assertEqual(sum(bill["tokens"].values()),bill["allTokens"])
            self.assertEqual(bool(sum(bill["evidence"]["trace-reconstruction"].values())),slot["arm"]==a.CERT)
            for key in ("active","projected"):
                bad = deepcopy(totals)
                if key=="active":
                    del bad["wholeFiles"]["tests/framework/KernelDeps.lean"]
                else:
                    bad["generated"]["PureInput"] -= 1
                with self.assertRaises(ValueError):
                    R.prices(case,slot,texts,bad)
        self.assertEqual(paths,files)
        self.assertTrue(all((p.ROOT/f).is_file() for f in files-set([p.SELF,a.SELF])))
        self.assertIn("examples/library/queue.hpp",paths)
        self.assertIn("examples/library/int_list.hpp",paths)
        self.assertIn("examples/library/conversion_method.cpp",paths)
        self.assertEqual(positive,{"queue":[164,180,519],"reverse":[216,531,362],"next-code":[485,413,748],
                                   "offset":[850,732,1195],"checksum":[721,701,1144]})

    def test_scope_and_trace_mutation(self):
        for slot in self.series:
            texts,case,_=R.recipe(HERE,slot,self.deps)
            poison = "import tests.framework.pure.Native\n"+texts[a.MEASURED]
            with patch.object(a,"application",return_value=poison),self.assertRaises(ValueError):
                R.recipe(HERE,slot,self.deps)
            logs = synthetic(slot,texts)
            observed=R.reports(case,slot,texts,logs)
            self.assertEqual(observed["attempts"],sum(len(leaf[3]) for leaf in a.traces(slot)))
            for mod in texts:
                with self.assertRaises(ValueError):
                    R.reports(case,slot,texts,dict(logs,**{mod:logs[mod].partition("\n")[2]}))
            for old,new in [("propext","sorryAx"),(a.roots(slot)[2],"Other.goal")]:
                bad = logs[a.MEASURED].replace(old,new)
                with self.assertRaises(ValueError):
                    R.reports(case,slot,texts,dict(logs,PureInput=bad))
            if slot["arm"]==a.DIRECTED:
                item,_,rest = logs[a.MEASURED].partition("\n")
                for f,v in (("nodes",129),("inputs",False),("declaration","Other"),("rank",0),
                            ("attempts",["linear"]),("extra",1),("kind","integer")):
                    bad = json.dumps(dict(json.loads(item[5:]),**{f:v}),separators=(",",":"))
                    with self.assertRaises(ValueError):
                        R.reports(case,slot,texts,dict(logs,PureInput="pure "+bad+"\n"+rest))

    def test_charge_and_clock(self):
        slot = self.series[-1]
        folder = HERE/"unused"
        texts,case,_ = R.recipe(folder,slot,self.deps)
        ctx = dict(system=FAKE,case=case,limits=R.LIMITS)
        steps = list(R.steps(folder,ctx))
        rows = [(s["name"],dict(startNs=i*10,endNs=i*10+9,peakKiB=1,userUs=i,systemUs=i))
                for i,s in enumerate(steps,1)]
        summary = R.summarize(case,rows,1,len(rows)*10+10)
        self.assertEqual(summary["otherNs"],len(rows)+9)
        self.assertEqual(summary["stages"]["replay"]["commands"],3)
        with self.assertRaises(ValueError):
            R.summarize(case,rows[:-1],1,1000)
        with self.assertRaises(ValueError):
            R.summarize(case,rows,1,20)
        job = R.command(HERE,SRC,slot,FAKE)
        child = dict(startNs=2,endNs=3,userUs=1,systemUs=1,exit=0,peakKiB=123)
        with patch.object(p.replay,"verify",side_effect=AssertionError("premature verification")), \
                patch.object(Path,"read_bytes",autospec=True,side_effect=lambda path:texts[path.stem].encode()), \
                patch.object(p,"digest",return_value="a"*64),patch.object(p.replay,"read",return_value={}):
            for mutation in ({},{"startNs":3},{"endNs":5},{"exit":1},{"peakKiB":0},{"userUs":-1}):
                with self.assertRaises(ValueError):
                    R.record(folder,ctx,texts,slot,job,"0"*64,1,4,[dict(child,**mutation)])


if __name__=="__main__":
    unittest.main()
