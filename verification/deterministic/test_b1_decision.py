"""In-memory decision fixtures. No live observations or proof oracles."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_decision as d
import test_b1_assist as t
from b1_decision import c, key, f, s, wire


def sample():
    return t.assist(t.setup(),False).decision()


def matrix():
    return dict(launch=d.maintenance.LAUNCH,protocols=dict(
        compare=dict(order="manifest",repeats=1,lane="serial"),
        ordered=dict(order="manifest",repeats=1,lane="serial"),
        paired=dict(order="alternating",repeats=5,lane="serial",passes=["fresh","repeat"])),
        cases={n:dict(cohort="known") for n in ("left","right","fixed")},
        rows=[dict(id="change",applications=["left","right"],arms=["explicit","control","proposed"],
                   protocol="compare",input="interactive",controls=["guard"],replay=["body"]),
              dict(id="decision",applications=["fixed"],arms=d.ARMS,protocol="ordered",input="interactive",
                   controls=d.CONTROLS,replay=["panel"])])


def series(cost=60,gain=12):
    policy=matrix()
    slots={"slot/"+r["slot"]:r for r in c.slots(policy,["change"])}
    alternatives=policy["rows"][0]["arms"]
    apps={n:dict(source=key(n),independent=True,laws=key([n,"laws"]),support=key("support"),
                budget=key("base"),controls=["guard"],caseLogic=False,
                authors=dict(explicit=80,control=75,proposed=cost)) for n in ("left","right")}
    doc=dict(frozenNs=8,strongest="control",candidate="proposed",applications=apps,alternatives=alternatives)
    obs=[]
    for k,r in slots.items():
        if r["protocol"]!="paired":
            continue
        start=10+len(obs)*130
        obs.append(dict(key=k,source=key(r["case"]),laws=apps[r["case"]]["laws"],support=key("support"),
                        controls=["guard"],budget=key("base"),host=key("cpu"),options=key("opt"),success=True,
                        clock=start,endNs=start+129,receipt=key(k),noise=key([k,"self"]) if r["arm"]=="control" else None,
                        owner=dict(startNs=start,endNs=start+129,command=key(["job",k]),sha256=key(["owner",k]),exit=0),
                        wallNs=100-(gain if r["arm"]=="proposed" else 0),
                        noiseNs=9*(-1)**r["trial"] if r["arm"]=="control" else None))
    return policy,slots,dict(change=dict(doc,plan=key(doc),observations=obs,evidence=key("times")))


def inspection(snapshot,studies):
    seal=snapshot["release"]
    src=dict(commit=seal["revision"],tree=seal["tree"])
    review=seal["review"]
    pairs=dict(schema=d.maintenance.SCHEMA+"/pairs",rows=[dict(label=k,comparisons=[dict(attempts=[dict(staleHits=[])])])
                                                          for k in d.maintenance.LABELS])
    timings=dict(schema=d.panel.SCHEMA,scope="known-matched-timing-only",acceptance=False,pairs=list(range(20)),
                 failedOwners=[])
    price=dict(schema="theseus.b1-impact/1",coverage=dict(tasks=21,panel=16,targets=27),revision=matrix()["launch"],
               sourceThreshold=True,acceptance=False,promotion=False,review=key("graph"))
    flags=dict.fromkeys("sameJudgments strongestFallback noHiddenShift roles controls budgets replay closures publicCoverage meaningfulBodies separateCallers frozenPaths analyses".split(),True)
    audit=dict(revision=src["commit"],tree=src["tree"],review=review,release=key(seal),assisted=snapshot["head"],
               timings=key(timings),costs=key(price),edits=key(pairs),series=key(studies),checked=flags,
               freezeNs=9,fallback=key("old"),candidate=key("next"),inspector=key("inspector"),findings=key("audit"),
               **t.prior.clock(50000))
    return src,review,pairs,timings,price,audit


def decide(snapshot,options=None,edit=None):
    policy,slots,studies=options or (matrix(),{}, {})
    src,review,pairs,timings,price,audit=inspection(snapshot,studies)
    if edit:
        edit(audit,timings,price)
    return d.policy(src,review,slots,policy,sorted(studies),snapshot,pairs,timings,price,t.sealed(audit),studies,
                    (snapshot["afterNs"],snapshot["utcAfterNs"]))


class Decision(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.initial=sample()

    def setUp(self):
        self.state=deepcopy(self.initial)

    def test_measured(self):
        result=decide(self.state)
        self.assertTrue(result["eligible"])
        self.assertEqual(result["choice"],"fallback")
        self.assertFalse(result["acceptance"])
        tfer=result["transfer"]
        self.assertEqual(tfer["unseen"],s.LIBS[1:])
        self.assertTrue(tfer["providers"][s.LIBS[0]]["openClients"])
        self.assertFalse(tfer["providers"][s.LIBS[0]]["clients"])
        self.assertFalse(tfer["loops"][s.LOOPS[1]]["complete"])
        self.assertTrue(tfer["firstFailures"])
        self.assertEqual(list(result["controls"]),d.CONTROLS)

    def test_authorship(self):
        self.state["release"]["selfAuthored"].append(self.state["release"]["denominator"][s.LIBS[2]])
        result=decide(self.state,series())
        self.assertFalse(result["transferMet"] or result["eligible"])
        self.assertEqual(result["choice"],"fallback")

    def test_unsupported(self):
        for field in ("roles","noHiddenShift","budgets","analyses","meaningfulBodies","replay"):
            result=decide(self.state,series(),lambda x,*_: x["checked"].update({field:False}))
            self.assertFalse(result["eligible"])
            self.assertIn(field,result["unmet"])
        for field in ("edits","release","timings","costs","assisted","tree","review","series"):
            with self.assertRaises(ValueError):
                decide(self.state,None,lambda x,*_:x.update({field:key("other")}))

    def test_delivery_order(self):
        self.assertRaises(ValueError,decide,self.state,None,lambda x,*_:x.update(startNs=1))
        def failed(audit,timings,price):
            timings["failedOwners"].append(key("stopped"))
            audit.update(timings=key(timings))
        self.assertFalse(decide(self.state,series(),failed)["impactMet"])
        self.assertFalse(decide(t.assist(t.setup(True),False).decision(),series())["publicMet"])
        self.state["jobs"][d.a.ORDER[2]]["receipt"]["unresolved"].append("caller.link")
        self.assertFalse(decide(self.state)["eligible"])

    def test_unreported(self):
        policy,slots,studies=series()
        self.assertRaises(ValueError,decide,self.state,(policy,slots,{}))
        src,review,pairs,timings,price,audit=inspection(self.state,studies)
        pairs["rows"][1]["comparisons"][0]["attempts"][0]["staleHits"].append("old")
        audit["edits"]=key(pairs)
        result=d.policy(src,review,slots,policy,list(studies),self.state,pairs,timings,price,t.sealed(audit),studies,
                        (self.state["afterNs"],self.state["utcAfterNs"]))
        self.assertFalse(result["eligible"])
        self.assertEqual(result["stale"],[d.maintenance.LABELS[1]])

    def test_robust(self):
        for cost,gain,ok in [(75,10,True),(75,9,False),(74,-9,True),(74,-10,False),(75,0,False)]:
            result=decide(self.state,series(cost,gain))
            self.assertEqual(result["choice"]=="candidate",ok)
            self.assertEqual(len(result["decisions"]["change"]["contrasts"]),4)
            self.assertEqual(result["selected"],key("next" if ok else "old"))

    def test_series(self):
        for change in (dict(budget=key("raised")),dict(controls=[]),dict(success=False),dict(support=key("case"))):
            options=series()
            options[2]["change"]["observations"][0].update(change)
            result=decide(self.state,options)
            self.assertEqual(result["choice"],"fallback")
            self.assertTrue(result["decisions"]["change"]["reasons"])
        for mutation in (lambda rows:rows.pop(),lambda rows:rows.reverse(),
                         lambda rows:rows[1].update(receipt=rows[0]["receipt"]),
                         lambda rows:rows[1].update(clock=rows[0]["clock"]),
                         lambda rows:rows[0].update(host=key("other"))):
            options=series()
            mutation(options[2]["change"]["observations"])
            self.assertRaises(ValueError,decide,self.state,options)

    def test_closing(self):
        result=decide(self.state)
        slots={"slot/"+x["slot"]:x for x in c.slots(matrix(),[])}
        roster=d.scope(dict(commit=result["revision"]),slots,matrix())
        anchors=[]
        prev=None
        for i,arm in enumerate(d.ARMS):
            obj=d.packet(result,arm,prev)
            e=dict(**t.prior.clock(50003+3*i),command=key(roster[i]),stdin=c.digest(wire(obj)),
                   stdout=c.digest(wire(d.attest(arm,obj))),stderr=c.digest(b""),exit=0)
            anchors.append(e)
            prev=f.stamp(dict(arm=arm,packet=obj,anchor=e,**{k:e[k] for k in ("command","startNs","endNs","exit")}))["sha256"]
        final=d.close(roster,result,anchors)
        args=[None]*7
        with patch.object(d,"prepare",return_value=(roster,result)):
            self.assertEqual(final,d.check(*args,anchors,final["owners"]))
            self.assertRaises(ValueError,d.check,*args,anchors,final["owners"][::-1])
        self.assertRaises(ValueError,d.close,roster,result,anchors[::-1])
        self.assertRaises(ValueError,d.close,roster,dict(result,choice="candidate"),anchors)
        self.assertRaises(ValueError,d.close,roster,result,[anchors[0],dict(anchors[1],startNs=anchors[0]["endNs"]-1)])


if __name__=="__main__":
    unittest.main()
