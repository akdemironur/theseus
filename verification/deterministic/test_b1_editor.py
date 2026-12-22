"""Public source cuts and invented LSP/job packets only. No editor or proof process."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch


def isolate(event,args):
    if event in {"os.exec","os.system","os.fork","os.posix_spawn","socket.connect","subprocess.Popen"}:
        raise AssertionError(event)


if __name__=="__main__":
    sys.addaudithook(isolate)

sys.path[:0] = [str(Path(__file__).resolve().parent),str(Path.cwd()/"verification/deterministic")]
import b1_editor as e
import b1_coverage

ROOT = Path("/imaginary")
MATRIX = json.loads((e.HERE/"matrix/plan.json").read_text())
MATRIX["rows"] = [r for r in MATRIX["rows"] if r["id"]=="editor"]
SLOTS = {"slot/"+s["slot"]:s for s in b1_coverage.slots(MATRIX,[])}
SRC = dict(commit="d"*40)


def generated(side):
    return [f"import Theseus.Declarations\ndef Pair.{sym} : Theseus.Program :=\n  {{}}\n"
            for sym in (side.lower(),"edit"+side)]


def document_texts(side):
    raw = e.snap.text
    def text(path):
        if path.parent==ROOT:
            return generated(side)[int(path.stem=="Edit"+side)]
        return raw(path)
    with patch.object(e.snap,"text",text):
        return e.versions(side,ROOT)


def packet(side,name,v,pair,start):
    ver = v-1
    program = "Pair."+[side.lower(),"edit"+side][ver]
    message = program+" : Theseus.Program"
    ref = dict(uri=(ROOT/"work"/(name+".lean")).as_uri(),version=v)
    diagnostics = []
    goals,count = None,0
    if name.startswith("Receipt"):
        claim,units = ("Iteration",["body","edited"]) if side=="A" else ("Parent",["2","3"])
        message = e.snap.PARENTS[side]+f" {claim} a {program} {units[ver]} ∧ "+f" (world a {program})"*3
        for decl in [e.snap.PARENTS[side],"Observers.retained"+side]:
            line = pair[ver].splitlines().index("#print axioms "+decl.split(".")[-1])
            where = dict(start=dict(line=line,character=0),end=dict(line=line,character=6))
            diagnostics.append(dict(range=where,severity=3,message=f"'{decl}' depends on axioms: {e.AXIOMS}"))
        goals,count = dict(goals=[]),int(side=="B")
        if count:
            k = 31+ver
            goals["goals"] = [f'Segment {program} Replace.assignment "{k}:5" "{k}:11" (some (j, n))) {units[ver]}))']
    hover,goal = e.snap.probe(name,v,pair[ver])
    return dict(wait=ref,reply={},progress=[dict(textDocument=ref,processing=[])],
                publications=[dict(ref,diagnostics=diagnostics)],symbol=dict(contents=dict(value=message)),
                goals=goals,interactiveGoalCount=count,hover=hover,position=goal,
                connected=v==1,textHash=e.t.sha(pair[ver].encode()),beginNs=start,endNs=start+6,
                waitedNs=4,queryNs=1,changes=e.snap.changes(*pair) if v==2 else [])


def sample(side):
    docs = document_texts(side)
    meta = dict(e.server_recipe(ROOT,side),beginNs=11,readyNs=20,endNs=80,
                server={"serverInfo":{"name":"Lean 4 Server"}})
    packets = {}
    for name,pair in docs.items():
        for v in (1,2):
            packets[f"{name}-{v}"] = packet(side,name,v,pair,25+10*len(packets))
    return [ROOT,side,docs,meta,packets,dict(startNs=10,endNs=85)]


class Editor(unittest.TestCase):
    def test_both_cases(self):
        self.assertEqual(list(SLOTS.values()),[e.slot("edit-a"),e.slot("edit-b")])
        def project(records=SLOTS,routes=None):
            with patch.object(e,"bind",lambda root,src,s:e.descriptor(root,src["commit"],s)):
                return e.project(ROOT,SRC,records,routes)
        jobs,missing = project()
        self.assertEqual((list(jobs),missing),(list(SLOTS),{}))
        routes = {}
        for i,(k,j) in enumerate(jobs.items()):
            self.assertEqual(j["keys"],[k])
            self.assertEqual(j["argv"][-3:],["slot",str(ROOT),SLOTS[k]["case"]])
            self.assertNotIn("LEAN_PATH",j["env"])
            routes[k] = dict(command=e.key(j),ordinal=0,output=j["output"],wave=i+1)
        self.assertEqual(project(routes=routes),(jobs,{}))
        a,b = SLOTS
        for delta in (dict(wave=2),dict(command=routes[b]["command"]),dict(ordinal=1),dict(output=routes[b]["output"])):
            with self.assertRaises(ValueError):
                project(routes={**routes,a:dict(routes[a],**delta)})
        for delta in (dict(trial=2),dict(controls=[]),dict(policy="0"*64),dict(arm="fresh"),dict(output="fresh")):
            with self.assertRaises(ValueError):
                project(records={**SLOTS,a:dict(SLOTS[a],**delta)})
        for records in [{a:SLOTS[a]},dict(reversed(list(SLOTS.items())))]:
            with self.assertRaises(ValueError):
                project(records)

    def test_scope(self):
        files = e.support_sources()
        self.assertTrue(set(files)==set(e.NAMES)|{e.base.UMBRELLA})
        self.assertFalse(e.t.BLOCKED.intersection(files))
        named = set(e.base.NATIVE)|set(e.NAMES)
        pins = {m+".olean":dict(path="local/"+m+".olean") for m in named}
        e.object_set(pins)
        for name in ("ReceiptCount","ReceiptReset","MeasuredCount","MeasuredReset"):
            with self.assertRaises(ValueError):
                e.object_set(dict(pins,**{name+".olean":dict(path="local/"+name+".olean")}))
        with self.assertRaises(ValueError):
            e.object_set({k:v for k,v in pins.items() if k!="Compare.olean"})
        sources = e.sources(list(SLOTS.values()))
        for module in e.NAMES:
            self.assertIn(str(e.snap.source(module).relative_to(e.ROOT)),sources)
        for name in ("editor/snapshots.py","editor/check.py","editor/lsp.py"):
            self.assertIn(e.BASE+name,sources)

    def test_live(self):
        for side in "AB":
            args = sample(side)
            report = e.snapshots(*args)
            self.assertEqual(report["startupNs"],9)
            self.assertEqual(len(report["snapshots"]),4)
            self.assertEqual(len(report["staleControls"]),10)
            self.assertIs(report["freshAcceptance"],False)
            self.assertIsNone(report["savings"])
            self.assertEqual(list(report["controls"]),["report:snapshot-credited-as-fresh"])
            parent = e.live_names(side)[1]
            old,new = args[2][parent]
            self.assertEqual(new,e.snap.source(parent).read_text())
            self.assertNotEqual(old,new)
            self.assertEqual(e.data.applied(old,e.snap.changes(old,new)),new)
            self.assertEqual(old.count("#print axioms"),2)
            for delta in [dict(savings=0),dict(freshAcceptance=True),dict(timing="fresh"),
                          dict(side="B" if side=="A" else "A"),dict(command=["lean"]),
                          dict(beginNs=5),dict(readyNs=26),dict(endNs=88)]:
                bad = deepcopy(args)
                bad[3].update(delta)
                with self.assertRaises(ValueError):
                    e.snapshots(*bad)

    def test_mutations(self):
        for side in "AB":
            args = sample(side)
            for name in e.live_names(side):
                old = args[4][name+"-1"]
                for delta in [dict(beginNs=14),dict(endNs=77,queryNs=80),dict(connected=True),
                              dict(wait=old["wait"]),dict(symbol=old["symbol"]),dict(progress=old["progress"]),
                              dict(publications=old["publications"]),dict(textHash=old["textHash"]),dict(changes=[]),
                              dict(hover={"line":0,"character":0}),dict(savings=42),dict(waitedNs=True)]:
                    bad=deepcopy(args)
                    bad[4][name+"-2"].update(delta)
                    with self.assertRaises(ValueError):
                        e.snapshots(*bad)
            parent = e.live_names(side)[1]
            bad = deepcopy(args)
            bad[4][parent+"-2"]["publications"][0]["diagnostics"][0]["message"]="sorryAx"
            with self.assertRaises(ValueError):
                e.snapshots(*bad)
            if side=="B":
                bad = deepcopy(args)
                bad[4][parent+"-2"]["goals"] = bad[4][parent+"-1"]["goals"]
                with self.assertRaises(ValueError):
                    e.snapshots(*bad)

    def test_exclusive_charges(self):
        for side in "AB":
            stages = []
            for i,(name,phase) in enumerate(e.stages_for(side)):
                usage = dict(startNs=2+i*10,endNs=9+i*10,userUs=1,systemUs=2,peakKiB=20+i)
                stages.append(dict(name=name,phase=phase,usage=usage))
            self.assertEqual(len(stages),36)
            clock = dict(startNs=1,endNs=361)
            costs = e.accounting(side,stages,clock)
            charges = costs["charges"]
            self.assertEqual(costs["otherNs"]+sum(c["wallNs"] for c in charges.values()),360)
            self.assertEqual(charges["session-reload"]["wallNs"],7)
            self.assertEqual(charges["dependency-cost"]["commands"],33)
            self.assertEqual(charges["parent"]["commands"],2)
            self.assertEqual(charges["parent"]["peakKiB"],55)
            bad_order = deepcopy(stages)
            bad_order[1]["usage"]["startNs"] = 8
            for bad in [stages[:-1],stages[-3:],stages[1:],stages[:1]+stages,list(reversed(stages)),bad_order]:
                with self.assertRaises(ValueError):
                    e.accounting(side,bad,clock)
            with self.assertRaises(ValueError):
                e.accounting(side,stages,dict(clock,endNs=353))
            with self.assertRaises(ValueError):
                e.accounting("A" if side=="B" else "B",stages,clock)


if __name__=="__main__":
    unittest.main()
