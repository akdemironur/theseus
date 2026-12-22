"""Public source plans and synthetic records only. Reject any attempt to create a child."""
import ast
from copy import deepcopy
import json
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch


def forbid(event,_):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


if __name__=="__main__":
    sys.addaudithook(forbid)
HERE = Path(__file__).resolve().parent
V = Path.cwd()/"verification/deterministic"
sys.path[:0] = [str(HERE),str(V)]
import b1_join as j
import b1_normalize as b
import b1_projection as p

FAKE = dict(roots=["/synthetic/lib"],tools={tool:dict(path="/synthetic/bin/"+tool)
            for tool in "lean checker lake clang importer".split()})
SRC = {"commit":"b"*40}


def norm(name,share=True,**changes):
    record = dict(visited=29,depth=9,scopes=4,binders=2,eligible=4,distinct=3,hits=1,
                  reused=int(share),mismatches=0)
    record.update(changes)
    return f"normalize some ({name}) sharing={str(share).lower()} "+json.dumps(record)


def fake(mod,slot,texts,case):
    logs = dict.fromkeys(case["order"],"")
    for name,text in texts.items():
        lines = []
        current = None
        for line in text.splitlines():
            if line.startswith("namespace "):
                current = line.split()[1]
            if line.startswith("theorem "):
                active = current+"."+line.split()[1]
            hit = re.match(r"^  cpp_(count|share)_terms =>",line)
            if hit:
                lines.append(norm(active,hit[1]=="share"))
            if line.startswith("  · cpp_share_terms =>"):
                lines.append(norm(active))
            if line.startswith("#cpp_expect "):
                lines.append("matched "+line.split()[1])
            if line.startswith("#print axioms "):
                lines.append("'"+line.split()[2]+"' depends on axioms: [propext]")
            if line.startswith('  logInfo "'):
                lines.append(line.split('"')[1])
        logs[name] = "\n".join(lines)+"\n"
    return logs


class Trials(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix = json.loads((V/"matrix/plan.json").read_text())
        cls.slots = {m:m.runner.base_slots(cls.matrix) for m in (b,j)}
        cls.deps = {m:m.runner.support() for m in cls.slots}
        cls.items = {m:{(s["case"],s["arm"]):(s,*m.runner.recipe(HERE,s,cls.deps[m]))
                     for s in slots.values()} for m,slots in cls.slots.items()}

    def jobs(self,m,slots=None,routes=None):
        return m.runner.proposals(HERE,SRC,slots or self.slots[m],routes,self.matrix,FAKE)

    def test_resolution(self):
        # Inspect the companion patch. Do not import or invoke the real resolver.
        for file in ("b1_resolver.py","test_b1_resolver.py"):
            original = (V/file).read_text()
            patched = original
            if HERE!=V and (HERE/"resolver.py").exists():
                import resolver
                for anchor,addition in resolver.ADDS[file]:
                    self.assertEqual(original.count(anchor),1)
                    patched = patched.replace(anchor,anchor+addition)
                self.assertTrue(resolver.change(file).startswith("--- a/"))
            ast.parse(patched)
            if file=="b1_resolver.py":
                self.assertEqual(original.split("def dispatch_join(")[1],patched.split("def dispatch_join(")[1])
                for arm in ("normalize","join"):
                    self.assertEqual(patched.count(f'    "{arm}": ("b1_{arm}.produce", "b1_{arm}.check")'),1)
                    self.assertEqual(patched.count(f'projections("{arm}", "{arm}", "{arm}")'),1)
            else:
                for arm in ("normalize","join"):
                    self.assertEqual(patched.count(f'add("{arm}", 6)'),1)

    def test_policy_routes(self):
        self.assertEqual(list(self.items[b]),[(s,a) for s in ("borrow","scan")
            for a in ("reduction","validated-sharing","staged-normalization")])
        self.assertEqual(list(self.items[j]),[(s,a) for s in ("iterator","owner-gate")
            for a in ("normalized-direct","named-tail","typed-join")])
        keys,outputs = set(),set()
        for mod,slots in self.slots.items():
            jobs,missing = self.jobs(mod)
            self.assertFalse(missing)
            self.assertEqual(list(jobs),list(slots))
            keys.update(jobs)
            outputs.update(t["output"] for t in jobs.values())
            routes = {k:dict(command=p.key(v),wave=i,ordinal=0,output=v["output"])
                      for i,(k,v) in enumerate(jobs.items(),1)}
            self.assertEqual(self.jobs(mod,routes=routes)[0],jobs)
            for field,value in (("wave",1),("command","0"*64),("ordinal",1),("output","other")):
                wrong = deepcopy(routes)
                wrong[list(wrong)[1]][field] = value
                with self.assertRaises(ValueError):
                    self.jobs(mod,routes=wrong)
            with self.assertRaises(ValueError):
                self.jobs(mod,dict(reversed(list(slots.items()))))
            with self.assertRaises(ValueError):
                mod.sources(list(slots.values())[:-1])
            with self.assertRaises(ValueError):
                row = next(t for t in self.matrix["rows"] if t["id"]==mod.runner.ROW)
                mod.runner.base_slots({"rows":[dict(row,controls=[])]})
            extra = dict(next(iter(slots.values())),protocol="paired")
            self.assertEqual(list(self.jobs(mod,dict(slots,additional=extra))[1]),["additional"])
        self.assertEqual((len(keys),len(outputs)),(12,12))

    def test_projection(self):
        seen = set()
        for m,rows in self.items.items():
            for (site,arm),(s,t,c,files) in rows.items():
                seen.add(t[m.MEASURED])
                self.assertEqual(list(m.controls(s)),s["controls"])
                self.assertEqual(list(m.endpoints(s)),s["replay"])
                self.assertEqual(list(m.targets(s)[1].values()),
                                 list(m.targets(rows[site,m.ARMS[0]][0])[1].values()))
                self.assertEqual([z for z in c["order"] if z in t],list(t))
                self.assertEqual(set(t)&p.links.restrict(m.MEASURED,c["graph"],c["native"])["graph"].keys(),
                                 {m.MEASURED})
                self.assertIn(m.SELF,files)
                self.assertIn(b.SELF,files)
                for k,v in m.targets(s)[1].items():
                    self.assertIn("#cpp_expect "+k+" : "+v,t[m.AUDIT])
        self.assertEqual(len(seen),12)

    def test_normalization(self):
        for (site,arm),(s,t,c,files) in self.items[b].items():
            primary,control,audit = t.values()
            self.assertFalse(c["native"])
            self.assertNotIn("tests.framework.plan.NormalizeBorrow",c["graph"])
            self.assertNotIn("tests.framework.plan.NormalizeScan",c["graph"])
            self.assertIn("forceCollision",Path("Theseus/Framework/Normalize.lean").read_text())
            self.assertIn("prepare both true true",control)
            self.assertEqual(control.count("saved.restore"),2)
            self.assertIn("mkApp2 image unsigned value",control)
            self.assertIn("fail_if_success cpp_share_terms => constructor",control)
            self.assertIn("checkModules env [`Theseus.Framework.Normalize]",audit)
            self.assertEqual("cpp_share_terms =>" in primary,arm!="reduction")
            self.assertEqual("Measure." in primary,arm=="staged-normalization")
            if site=="borrow":
                for method in (".write",".join",".split"):
                    self.assertIn(arm.split("-")[0].replace("validated","shared")+method,primary)
                self.assertIn("restoreUpdated",primary)
            else:
                self.assertIn("examples/library/search_selection.cpp",files)
                self.assertEqual(primary.count("cpp_replay "),13)
                self.assertIn("ops data space "+b.endpoints(s)["normalization"].split(".")[-1],primary)
                self.assertIn("(release w m F)",primary)

    def test_join(self):
        for (site,arm),(s,t,c,files) in self.items[j].items():
            op,cut,ctrl,audit = (t[k] for k in (j.MEASURED,j.LINK,j.REVIEW,j.AUDIT))
            self.assertIn("fail_if_success exact proof",ctrl)
            self.assertIn("proof.frame F",ctrl)
            self.assertIn(".barrier :: k",ctrl)
            self.assertIn("count key proof.value",audit)
            self.assertIn("foreign proof",audit)
            for key,n in j.usage(s).items():
                self.assertIn(f"(`{key},{n})",audit)
            self.assertEqual("cpp_share_terms =>" in op,arm=="normalized-direct")
            self.assertIn("noStaleWord",ctrl)
            if site=="iterator":
                self.assertFalse(c["native"])
                self.assertIn("examples/library/vector.cpp",files)
                self.assertIn("CoreLife.mem_outgoing.mpr path",ctrl)
                self.assertIn("¬ArgumentOrder program reserveName",ctrl)
                self.assertIn("seen.noDereference",op)
                self.assertIn("withSaved (implementation",cut)
                self.assertEqual("Join.split " in op,arm=="typed-join")
                self.assertEqual(j.usage(s)[j.IT+"readSize"],[0,2,1][j.ARMS.index(arm)])
            else:
                self.assertEqual(c["native"],{j.FRONT:j.NATIVE})
                self.assertIn("bothOrders 2 m k vs one ∧ bothOrders 3",ctrl)
                self.assertEqual("Join.fork " in op,arm=="typed-join")
                self.assertIn("normal 27",t[j.WITNESS])
                self.assertNotIn("import Join",t[j.WITNESS])
                self.assertIn(j.endpoints(s)["operation"].split(".")[-1]+" (Applications.Owner.implementation",cut)
                self.assertIn("VerifiedMain program (· = 27)",cut)

    def test_misbound(self):
        for m in self.items:
            with self.assertRaises(ValueError),patch.dict(m.PINS,{next(iter(m.PINS)):"0"*64}):
                m.runner.support()
        s,t,c,_ = self.items[b]["scan","reduction"]
        crossed = self.items[b]["scan","staged-normalization"][1][b.MEASURED]
        for x in (crossed,"import tests.framework.plan.NormalizeScan\n"+t[b.MEASURED]):
            with self.assertRaises(ValueError),patch.object(b,"positive",return_value=x):
                b.runner.recipe(HERE,s,self.deps[b])
        s,t,c,_ = self.items[j]["owner-gate","named-tail"]
        for k in (j.MEASURED,j.LINK):
            bad = dict(t)
            bad[k] = self.items[j]["owner-gate","typed-join"][1][k]
            with self.assertRaises(ValueError):
                j.boundaries(s,c,bad)
        bad = deepcopy(c)
        bad["native"][j.FRONT]["flags"].pop()
        with self.assertRaises(ValueError):
            j.boundaries(s,bad,t)
        bad = deepcopy(c)
        bad["graph"][j.WITNESS]["imports"].append(j.LINK)
        with self.assertRaises(ValueError):
            j.boundaries(s,bad,t)
        with self.assertRaises(ValueError),patch.object(b,"digest",return_value="f"*64):
            b.native_files(c,j.UNITS)

    def test_counter(self):
        n = "NormalizeScan.scan"
        self.assertEqual(b.counter(norm(n),n,True)["reused"],1)
        self.assertEqual(b.counter(norm(n,False),n,False)["reused"],0)
        for bad in [norm(n,**d) for d in (
                  dict(visited=250001),dict(depth=2049),dict(depth=2),dict(scopes=1),
                  dict(scopes=50),dict(extra=0),dict(distinct=0,hits=4,reused=4),
                  dict(hits=True),dict(hits=-1),dict(eligible=5),dict(reused=0),dict(mismatches=7))]+[
                  norm(n,False),norm(n+"2"),norm(n).replace('{"visited":','{"visited":1,"visited":')]:
            with self.assertRaises(ValueError):
                b.counter(bad,n,True)

    def test_reports(self):
        for m,rows in self.items.items():
            for (site,arm),(s,t,c,_) in rows.items():
                with self.subTest(site=site,arm=arm):
                    logs = fake(m,s,t,c)
                    report = m.runner.reports(c,s,t,logs)
                    self.assertEqual(report["checks"],m.markers(s))
                    self.assertEqual(report["types"],m.targets(s)[1])
                    self.assertEqual(len(report["measured"]["counts"]),
                        (2 if site=="scan" else 1) if m is b else int(arm=="normalized-direct"))
                    with self.assertRaises(ValueError):
                        m.runner.reports(c,s,t,dict(reversed(list(logs.items()))))
                    for k in t:
                        for wrong in ["",logs[k]+"spoof\n",logs[k]+logs[k]]:
                            with self.assertRaises(ValueError):
                                m.runner.reports(c,s,t,dict(logs,**{k:wrong}))
                    old = logs[m.MEASURED]
                    for bad in [old.replace("[propext]","[alien]"),
                                old.replace("' depends","2' depends")]:
                        with self.assertRaises(ValueError):
                            m.runner.reports(c,s,t,dict(logs,**{m.MEASURED:bad}))
                    if m is b:
                        no_binder = logs[b.REJECT].replace("replay:binder-change","replay:metavariable-change")
                        with self.assertRaises(ValueError):
                            b.runner.reports(c,s,t,dict(logs,NormalizeReject=no_binder))
                        head = norm(b.endpoints(s)["normalization"],arm!="reduction",hits=0,distinct=4,reused=0)
                        with self.assertRaises(ValueError):
                            b.runner.reports(c,s,t,dict(logs,NormalizeInput=head+"\n"+old.split("\n",1)[1]))

    def test_anchors_and_costs(self):
        for m in self.items:
            jobs,_ = self.jobs(m)
            r,seen = m.runner,set()
            row = next(x for x in self.matrix["rows"] if x["id"]==r.ROW)
            for key,job in jobs.items():
                slot,folder = self.slots[m][key],HERE/job["output"]
                t,c,files = r.recipe(folder,slot,self.deps[m])
                seen.update(files)
                steps = {ev["name"]:ev for ev in r.steps(folder,dict(limits=r.LIMITS,system=FAKE,case=c))}
                self.assertEqual(job["keys"],[key])
                for name in ("argv","env"):
                    self.assertEqual(job[name],steps["compile-"+m.MEASURED][name])
                self.assertEqual(steps["replay"]["argv"][2:],c["order"])
                self.assertEqual([k.removeprefix("compile-") for k in steps if k.startswith("compile-")],c["order"])
                if slot["case"]=="owner-gate":
                    read = steps["read-GuardMoveInput"]["argv"]
                    self.assertEqual(read[1:3],["import","tests/framework/guarded_move.cpp"])
                    self.assertEqual(read[4:],["--name","Campaign.program","--link",
                                      "examples/library/unique_int.hpp","--include",".","--declarations"])
                    self.assertEqual(steps["write-GuardMoveInput"]["argv"],read+["--write"])
                else:
                    self.assertFalse(any(k.startswith(("write-","read-")) for k in steps))
                priced = [f for f in files if Path(f).suffix in {".lean",".cpp",".hpp",".py"}]
                raw = dict(wholeFiles=dict.fromkeys(priced,3),translated=dict.fromkeys(c["native"],5),
                           generated={name:p.n.lex(text,".lean") for name,text in t.items()},
                           generatedBytes=dict.fromkeys(t,11))
                bill = r.prices(c,slot,t,raw)
                self.assertEqual(bill["allTokens"],3*len(priced)+5*len(c["native"])+sum(raw["generated"].values()))
                self.assertEqual(sum(bill["applicationSplit"].values()),bill["tokens"]["application"])
                self.assertEqual(list(bill["evidence"]),row["charge"])
                stages = [(tag,dict(startNs=2*i,endNs=2*i+1,userUs=7,systemUs=2,peakKiB=3))
                          for i,tag in enumerate(steps,1)]
                stop = 2*len(stages)+2
                total = r.summarize(c,stages,1,stop)
                self.assertEqual(total["otherNs"]+sum(x["wallNs"] for x in total["stages"].values()),stop-1)
                self.assertEqual(list(total["builds"]),c["order"])
                self.assertEqual(total["stages"]["application"]["commands"],1)
                self.assertEqual(total["stages"]["replay"]["commands"],3)
                for omit in ("fresh-input","compile-"+m.MEASURED,"compile-"+m.AUDIT):
                    with self.assertRaises(ValueError):
                        r.summarize(c,[z for z in stages if z[0]!=omit],1,stop)
                for rejected in (dict(raw,wholeFiles={}),dict(raw,generated=dict(raw["generated"],**{m.MEASURED:0}))):
                    with self.assertRaises(ValueError):
                        r.prices(c,slot,t,rejected)
            self.assertEqual(sorted(seen),r.sources(list(self.slots[m].values())))


if __name__=="__main__":
    unittest.main()
