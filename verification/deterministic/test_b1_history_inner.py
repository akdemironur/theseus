"""Only generated observations and stubs. No specialist reader, compiler, engine or campaign."""
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_history_inner as inner
from b1_history_inner import proof as p, delegated as d, aux, transfer, h, r, key, digest

HERE = Path(__file__).resolve().parent


def put(path, value):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(value if type(value) is bytes else h.c.encode(value))
    return digest(path)


def grant(src,root,job,review,when=4):
    return dict(schema=d.SCHEMA+"/grant",revision=src["commit"],tree=src["tree"],review=review,
                key=job["keys"][0],root=str(root),command=key(job),before=3,endNs=when,sourcePlan=key(src),
                policy="sealed-read-only-no-processes-no-writes")


def transcript(grant, inventory, calls, answers, after):
    return dict(schema=d.SCHEMA,grant=key(grant),evidence=inventory,records=[
        dict(call=key(row),result=key(answer),startNs=after+2*i,endNs=after+2*i+1,exit=0,
             spawned=0,writes=0,userUs=7,systemUs=9,peakKiB=50)
        for i,(row,answer) in enumerate(zip(calls,answers,strict=True))])


class Cases(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(p,"evaluator",side_effect=AssertionError("real interpreter forbidden")))
        self.enterContext(patch.object(h.build,"environment",return_value={"LEAN_NUM_THREADS":"1"}))
        self.enterContext(patch.object(h.c,"policies",return_value=[dict(plan_sha256="c"*64)]))
        self.src = dict(commit="a"*40,tree="b"*40,files={})
        self.review = "9"*64
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.object(r,"ROOT",self.root/"b1"))

    def test_owners(self):
        reservations = {h.build.KEY:h.build.reservation(self.src)}
        for k in inner.KEYS:
            j = r.bind(self.root,self.src,k[7:])
            reservations[k] = {a:v for a,v in j.items() if a not in ("argv","env","output")}
        self.enterContext(patch.object(inner,"sources",return_value=None))
        self.enterContext(patch.object(h,"sources",return_value=None))
        jobs = inner.jobs(self.root,self.src,reservations)
        self.assertEqual([j["keys"][0] for j in jobs],inner.KEYS)
        self.assertEqual(len({key([j["argv"],j["env"]]) for j in jobs}),len(inner.KEYS))
        reservations[inner.KEYS[-1]]["lane"]="paired"
        with self.assertRaises(ValueError):
            inner.jobs(self.root,self.src,reservations)

    def test_empty_chain(self):
        for name in ["v1-controls","v2-recheck","v3-round1-recheck","v3-round2-assisted","v3-history-audit"]:
            with self.assertRaises(ValueError):
                inner.billing_inputs(self.root,self.src,name,self.review,{},20)

    def test_prior_copy_and_log(self):
        source = self.root/"a"
        target = self.root/"b"
        put(source/"one.bin",b"source")
        put(target/"one.bin",b"source")
        self.assertEqual(p.tree(source),p.tree(target))
        put(target/"one.bin",b"changed")
        self.assertNotEqual(p.tree(source),p.tree(target))
        report = dict(records=[],groups=2)
        p.stdout(['{"groups":2}']*2,report)
        for change in ('{"groups":1}', '{"groups":1,"groups":2}', '{"groups":2.0}'):
            with self.assertRaises(ValueError):
                p.stdout([change,'{"groups":2}'],report)

    def test_read_only_transfer(self):
        first = dict(groups=2,outcomes={"pass":2},direct=1,automatic=1,residuals=0,seconds=10)
        ref = dict(round="x",mode="first",billing={"bodies":4},emitters={},cases=[{"id":"x","seconds":3}],
                   summary=dict(roles={"client":first}), families={},observations={"pins":"Q","native":2})
        measured = deepcopy(ref)
        measured["observations"]["pins"]="Z"
        measured["cases"][0]["seconds"]=32
        measured["summary"]["roles"]["client"]["seconds"]=30
        self.assertEqual(transfer.comparable(measured),transfer.comparable(ref))
        measured["billing"]["bodies"]=5
        self.assertNotEqual(transfer.comparable(measured),transfer.comparable(ref))

    def test_gate(self):
        job = r.bind(self.root,self.src,"v1-transfer")
        ok = grant(self.src,self.root,job,self.review)
        for change in [dict(policy="external"),dict(endNs=10),dict(endNs=1),dict(root="/other"),
                       dict(sourcePlan="0"*64),dict(command="e"*64)]:
            with self.assertRaises(ValueError):
                d.preflight(self.src,self.root,"v1-transfer",job,self.review,3,dict(ok,**change),6)
        d.preflight(self.src,self.root,"v1-transfer",job,self.review,3,ok,6)

    def test_specialists(self):
        put(r.out(self.root,"v1-transfer")/"first/summary.json",{"synthetic":True})
        self.assertEqual(len(inner.KEYS),15)
        self.assertEqual(set(r.KEYS)-set(inner.KEYS),{*h.KEYS,h.V3})
        expected = [0,2,3,2,1,2,1,0,0,1,1,1,1,2,1]
        for k,n in zip(inner.KEYS,expected,strict=True):
            name = k[7:]
            calls = d.recipe(self.root,name,{})
            self.assertEqual(len(calls),n,name)
            for call in calls:
                self.assertIn(call["path"],{**d.SPECIAL,**r.PIN})
                self.assertNotIn(call["function"],{"main","execute","run","transfer","campaign","controls"})
            if name=="v3-history-audit":
                self.assertEqual([v["path"].split("/")[-1] for v in calls[0]["args"][-3:]],["recheck","assisted","first"])
        self.assertEqual(sum(expected),18)

    def test_call_contract(self):
        name = "v2-transfer"
        job = r.bind(self.root,self.src,name)
        seal = grant(self.src,self.root,job,self.review)
        calls = d.recipe(self.root,name,{})
        expected = [{"generator":{},"replay":{}},{"synthetic":1}]
        record = transcript(seal,"b"*64,calls,expected,40)
        def verify(t):
            return d.verify(seal,"b"*64,calls,expected,t,40,50)
        self.assertEqual(verify(record)["pin"],key(record))
        for k,v in {"startNs":39,"endNs":48,"result":key({}),"call":key(calls[1]),"exit":True,
                    "writes":1,"spawned":1,"peakKiB":False}.items():
            changed = deepcopy(record)
            changed["records"][0][k] = v
            with self.assertRaises(ValueError):
                verify(changed)
        for changed in [dict(record,evidence="c"*64),dict(record,grant="d"*64),dict(record,records=[])]:
            with self.assertRaises(ValueError):
                verify(changed)
        self.assertIsNone(d.verify(seal,"b"*64,[],[],None,40,50))

    def test_evaluation_controls(self):
        for label,number in zip(p.CONTROLS,[8,8,9,8,8,20],strict=True):
            cases, summary = p.control_targets(label)
            self.assertEqual(len(cases),number)
            rows = [dict(case=case,module=mod,role=role,status=status,direct=auto,automatic=auto,complete_case=done)
                    for (case,mod),(role,status,auto,done) in cases.items()]
            p.control_report(label,dict(summary,records=rows))
            rows[-1]["automatic"] = 1
            with self.assertRaises(ValueError):
                p.control_report(label,dict(summary,records=rows))
        self.assertEqual(p.control_targets("negative")[0]["Sample","Witness"][1],"failed audit")
        self.assertEqual(p.control_targets("rejected")[0]["Sample","Caller"][1],"failed audit")

    def test_status(self):
        stages = [dict(stage="proof",returncode=1,timeout=False)]
        result = dict(stage="proof",status="matched control")
        p.exited(stages,result)
        for change in (dict(timeout=0),dict(returncode=0),dict(stage="audit")):
            with self.assertRaises(ValueError):
                p.exited([dict(stages[0],**change)],result)
        with self.assertRaises(ValueError):
            p.exited(stages,dict(status="blocked"))

    def test_assistance(self):
        roles = dict(body=48,client=39,contract=48,control=39,header=39,link=39,program=39,safety=39,
                     witness=39,helper=537)
        rows = []
        for role,count in roles.items():
            for i in range(count):
                rows.append(dict(case=str(i%39),module=role+str(i),role=role,status="matched control" if role=="control"
                                 else "pass",complete_case=True,automatic=False,direct=False,wall_s=1))
        report = dict(round="v1-initial",mode="assisted",planned=39,complete=39,groups=906,roles=roles,
                      outcomes={"pass":867,"matched control":39},automatic_clients=0,automatic_bodies=0,records=rows)
        current = deepcopy(dict(report,mode="recheck"))
        current["records"][0]["wall_s"] = 99
        p.require_same_claims(current,report,"v3-round1-assisted")
        current["records"][0]["direct"] = True
        with self.assertRaises(ValueError):
            p.require_same_claims(current,report,"v3-round1-assisted")

    def test_post(self):
        rounds = {}
        for v in ("v1","v2","v3"):
            callers = []
            used = {}
            for i in range(39):
                family = str(i%4)
                laws = [dict(law="a",used=not(v=="v2" and i<7 and j==0)) for j in range(4 if i<27 else 3)]
                callers.append(dict(case=str(i),module="Caller",family=family,laws=laws))
                used.setdefault(family,{"a":0})["a"] += sum(s["used"] for s in laws)
            providers = [dict(case="0",module="Provider"+str(i),cases=list(map(str,range(16)))) for i in range(3)]
            rounds[v] = dict(callers=callers,histories=providers,use_by_family=used)
        totals = aux.post_counts(rounds)
        self.assertEqual([totals[k] for k in ("used","skipped","provider_claims")],[425,7,144])
        rounds["v2"]["callers"][0]["laws"][0]["used"] = True
        with self.assertRaises(ValueError):
            aux.post_counts(rounds)

    def test_nested_receipt(self):
        name = "v3-nested"
        job = r.bind(self.root,self.src,name)
        out = r.out(self.root,name)
        rows = []
        for i,step in enumerate(r.steps(self.root,name)):
            for k in ("TMPDIR","EPHYRA_REGRESSIONS_DIR"):
                Path(step["env"][k]).mkdir(parents=True,exist_ok=True)
            data = b"Ran 2 tests in 0.01s\n\nOK\n" if not i else b""
            rows.append(dict(step,startNs=11+2*i,endNs=12+2*i,exit=0,sha256=put(out/step["log"],data),
                             userUs=2,systemUs=3,peakKiB=99))
        put(out/"commands.json",rows)
        groups = {k:{str(i):dict(units=list(range(5))) for i in range(n)}
                  for k,n in dict(original=3,typed=2,reduced=3).items()}
        put(out/"pairs/summary.json",dict(results=groups))
        put(out/"prior/summary.json",dict(units=list(range(5))))
        seal = grant(self.src,self.root,job,self.review)
        args = self.root,self.src,job,self.review,dict(grant=seal)
        self.enterContext(patch.object(inner,"inputs",return_value=(name,({"test":1},"traversal"),{})))
        self.enterContext(patch.object(p,"evaluator",return_value=None))
        req = inner.requests(*args,10,21)
        expected = dict(repaired=True,groups=45,paired=digest(out/"pairs/summary.json"),prior=digest(out/"prior/summary.json"))
        signed = transcript(seal,req["evidence"],req["calls"],[expected],req["after"])
        body = inner.supervisor(*args,10,30,signed)
        before = dict(startNs=10,endNs=30,command=key(job),exit=0,sha256=put(out/"receipt.json",body))
        self.assertEqual(inner.check(*args[:4],before,args[4],signed)["result"],expected)
        for tr in (None,dict(signed,records=[])):
            with self.assertRaises(ValueError):
                inner.check(*args[:4],before,args[4],tr)
        put(out/"prior/summary.json",dict(units=[]))
        with self.assertRaises(ValueError):
            inner.check(*args[:4],before,args[4],signed)


if __name__=="__main__":
    unittest.main()
