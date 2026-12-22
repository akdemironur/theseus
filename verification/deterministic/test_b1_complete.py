"""Pure fixtures. Neither real inputs nor a supervisor are needed."""
from collections import defaultdict
from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
import sys
import unittest

sys.path[:0]=[str(Path(__file__).resolve().parent),str(Path.cwd()/"verification/deterministic")]
import b1_complete as x
from b1_complete import key as h, cp, c


def paired(stamps,slots,review,policy,loss):
    groups=defaultdict(list)
    ledger,measure,consumed,rows,events=[],[],[],[],[]
    for n,s in slots.items():
        if s["row"] not in ("edit","reuse"):
            continue
        cmd=stamps[n]
        pin=cmd["sha256"]
        groups[s["row"],s["trial"],s["output"]].append(dict(slot=n,receipt=pin))
        measure.append(dict(name=n,receipt=pin,**cmd))
        prep=[dict(mode="test")] if len(ledger)<60 else []
        ledger.append(dict(key=n,supervisor=pin,preparation=prep))
        if prep:
            consumed.append(dict(slot=n,mode="test"))
    for i,((row,t,output),arms) in enumerate(groups.items()):
        group=dict(row=row,trial=t,output=output)
        lo=measure[-1]["endNs"]+2*i
        event=dict(schema="theseus.b1-edit-join/1",acceptance=False,policy=h(group),group=group,arms=arms,
                   clock=dict(startNs=lo,endNs=lo+1))
        rows.append(event)
        pin=c.digest((json.dumps(event,sort_keys=True,indent=2)+"\n").encode())
        events.append(dict(name="join-"+h(group),command=h(group),receipt=pin,**event["clock"]))
    common=dict(authorization=h(policy),nextWave=dict(wave=104,startNs=lo+2))
    totals=dict(ledger=ledger,baselines=40,counters=Incremental().counters(loss))
    series=dict(schema="theseus.b1-edit-review/1",review=review,semantic=rows,measured=totals,**common)
    return (dict(measured=measure,joins=events,**common),
            dict(schema="theseus.b1-edit-consumption/1",review=review,series=series,consumed=consumed))


def fixture(loss=0):
    src=dict(commit="4"*40,tree="5"*40)
    review,run,clock=h("review"),h("run"),h("clock")
    row=dict(id="acceptance",phase=13,arms=x.ARMS,applications=["released"],input="interactive",
             charge=["driver-tests","all-gates","matched-exports"],controls=list(x.tests.REFERENCES),
             replay=["historical","occurrences"],protocol="ordered")
    matrix=dict(rows=[row],protocols=dict(ordered=dict(repeats=1,order="manifest",lane="serial")),
                cases=dict(released=dict(cohort="preserved")),launch="0"*40,schedule=dict(checkpoints=[11]))
    slots={"slot/"+s["slot"]:s for s in c.slots(matrix,[])}
    anchors=x.entries(src,matrix,slots)
    matrix["rows"].append(dict(id="overlap",phase=0,protocol="single"))
    keep="slot/original"
    slots[keep]=dict(row="preserve")
    refs=dict(original="abc",preserve=dict(slot=keep,policy=h(slots[keep]),requires=["original"]))
    hist=dict(status="checked-observations",revision=matrix["launch"],policy=h(refs),credits=0,
              receipts=[[n,h(n)] for n in refs])
    rows,final,stamps=[],[],{}
    def add(name,count=1,task=None,**s):
        keys=[name] if count==1 else [name]+[name+str(i) for i in range(1,count)]
        if s:
            for i,k in enumerate(keys):
                slots[k]=dict(condition=None,controls=["test"],replay=["proof"],ordinal=i,**s)
        wave=len(rows)+1
        job=task or dict(keys=keys,policy=h(keys),output="job-"+name)
        rows.append(dict(keys=keys,owner=name,reader="check",controller="prepare",handler="complete" if task else "sample",
                         wave=wave,job=job,digest=h(job)))
        t=100*wave
        stamps[name]=dict(command=h(job),sha256=h("stamp"+name),startNs=t,endNs=t+5,exit=0)
        for ordinal,k in enumerate(keys):
            final.append([k,dict(command=h(job),output=job["output"],kind="driver",ordinal=ordinal,wave=wave)])
    add("driver-tests")
    add("pilot",row="overlap",arm="smoke")
    add("a5-check")
    for typ,n in (("edit",6),("reuse",4)):
        for t in range(1,6):
            for mode in ("fresh","repeat"):
                for j in range(n):
                    add(typ+str(t)+mode+str(j),row=typ,trial=t,output=mode)
    add("checkpoint-11")
    add("first-seal")
    add("assist",row="assist")
    for arm in ("fallback","candidate"):
        add(arm,row="decision",arm=arm)
    add(anchors[0]["keys"][0],task=anchors[0])
    add("registry")
    add("legacy/effort")
    add("workflow",2,row="workflow")
    add("confirm/assist")
    add("fresh-aggregate")
    add("root-replays")
    add(anchors[1]["keys"][0],task=anchors[1])
    approved=dict(schema="theseus.static-coverage/1",status="planning-only",review=review,historical=refs,final=final)
    policy=dict(snapshot=h("source"))
    table=dict(schema="theseus.b1-resolver/1",source=src["commit"],review=review,status="reviewed-static",conflicts=[],
               unresolved=[],missingInputs={},execution=False,acceptance=False,reservations=len(final),boundKeys=len(final),
               jobs=rows,semantic=dict(status="separate-approval-required",count=20,policy=policy,proposedPin=h(policy)))
    ledger,edits=paired(stamps,slots,review,policy,loss)
    outer=dict(schema="theseus.b1-barrier/2",stamps=stamps,review=review,clock=clock,run=run,editLedger=ledger,
               historicalCredits=0,acceptance=False,newBodyCredits=0,missingJoinCount=0,pilotRequired=True,
               stops=[],policy=h("policy"),events=h("events"),scopes={},
               total=dict(owners=20+len(rows),attempts=20+len(rows),reservationKeys=len(final)))
    checkpoints={}
    observations=[]
    for e in rows:
        name=e["owner"]
        if e["handler"]=="complete":
            continue
        stamp=stamps[name]
        base=dict(observation=stamp["sha256"],status="checked-observations",items=e["keys"])
        if name=="driver-tests":
            ids=defaultdict(list)
            for suite,method in dict.fromkeys(x.tests.REFERENCES.values()):
                ids[c.BASE+"test_b1_"+suite+".py"].append(method)
            base.update(schema=x.tests.SCHEMA,summaries=[dict(suite=f,ids=v) for f,v in ids.items()],
                        methodCount=len(set(x.tests.REFERENCES.values())))
        if name=="registry":
            base=dict(registry=stamp["sha256"])
        if name=="legacy/effort":
            payload=dict(schema="theseus.b1-impact/1",acceptance=False,promotion=False)
            base.update(schema="theseus.b1-legacy-price/1",stage="effort",revision=src["commit"],
                        tree=src["tree"],review=review,exit=0,acceptance=False,command=stamp["command"])
            impact=x.Impact(h(base),payload)
        if name=="pilot":
            base.update(schema="theseus.b1-overlap/1",arms=[dict(arm="smoke",key="pilot",status="observed")],
                        receipts=[stamp["sha256"],stamps["a5-check"]["sha256"]])
        if name=="checkpoint-11":
            base.update(name=name,schema=cp.SCHEMA,revision=src["commit"],tree=src["tree"],review=review,run=run,
                        clock=clock,historical=h(hist),matrix=h(matrix),comparison=cp.maintenance(outer,edits,slots,stamps),
                        observations=checkpoints,stamps=dict(list(stamps.items())[:e["wave"]]),stops=[],previous=None,
                        supplements={name:dict(records=[dict(observed=h("extra"))])})
        if name=="root-replays":
            replay=dict(root="Sample",plan=h("case"),closure=h("closure"),imports=h("imports"),slots=2,aliases={})
            base.update(schema="theseus.b1-modeclose/1",stage=name,links=dict(aggregate=stamps["fresh-aggregate"]["sha256"]),
                        result=dict(groups=[replay["plan"]],aliases=0,audited=[replay],origins=[["case"]]))
        children=[]
        for i,k in enumerate(e["keys"]):
            path=["registry"] if name=="registry" else ["items",i]
            spec=slots.get(k.removeprefix("confirm/"))
            children.append(dict(key=k,policy=h(spec) if spec else e["job"]["policy"],disposition="checked",
                                 evidence=path,controls=[["test",path]] if spec else [],
                                 replay=[["proof",path]] if spec else []))
        obs=cp.Checked(name,stamp,"check",base,children)
        if name=="pilot":
            checkpoints.update(cp.checked_owner(obs,e,stamps,slots,[name,"a5-check"]))
        observations.append(x.Reading(obs,1,[]))
    decision=dict(schema="theseus.b1-decision/1",status="checked-decision",review=review,revision=src["commit"],
                  tree=src["tree"],owners=[stamps[k] for k in ("fallback","candidate")],
                  afterNs=stamps["candidate"]["endNs"],utcAfterNs=10,choice="fallback",eligible=False,
                  impactMet=False,transferMet=True,selected=h("selected"),acceptance=False)
    gate=dict(review=review,revision=src["commit"],tree=src["tree"],snapshot=policy["snapshot"],run=run,clock=clock,
              release=h(next(i.checked.result for i in observations if i.checked.owner=="first-seal")),
              assisted=stamps["assist"]["sha256"],isolation=h("isolated"),authority=h("authority"),
              historical=h(hist),cleanExport=h("clean"),afterNs=decision["afterNs"]+1,utcAfterNs=15)
    decision.update(pairedStamps={},impactPin=h(payload),release=gate["release"],assisted=gate["assisted"])
    return x.Context(src,slots,matrix,approved,table,outer,hist,edits,decision,gate,observations,impact),anchors


def view(ctx,names):
    prior={k:ctx.outer["stamps"][k] for k in names}
    missing=[k for e in ctx.table["jobs"] if e["owner"] not in prior for k in e["keys"]]
    return replace(ctx,impact=ctx.impact if "legacy/effort" in prior else None,outer=dict(ctx.outer,stamps=prior,missingKeys=missing,
                                  status=("projection" if missing else "full")+"-outer-only"))


def seal(ctx,jobs):
    opened=None
    for job in jobs:
        n,=job["keys"]
        names=list(ctx.outer["stamps"])
        i=names.index(n)
        code=x.dispatch(view(ctx,names[:i]),job,opened)
        stamp=ctx.outer["stamps"][n]
        anchor=dict(command=h(job),stdin=c.digest(x.wire(code)),stdout=c.digest(x.wire(x.attest(code["arm"],code))),
                    stderr=c.digest(b""),exit=0,startNs=stamp["startNs"],endNs=stamp["endNs"],
                    utcStartNs=stamp["startNs"]+1,utcEndNs=stamp["endNs"]+1,userUs=2,systemUs=1,peakKiB=12)
        stamp.update(x.stamp(dict(request=code,anchor=anchor)))
        stage=view(ctx,names[:i+1])
        report=x.check(stage,job,opened,anchor)
        if opened is None:
            opened=report
            gate=x.delivery(ctx,opened)
            assert gate["opening"]==stamp["sha256"]
            obs=next(r.checked for r in ctx.readings if r.checked.owner=="confirm/assist")
            obs.result.update(schema="theseus.b1-assist/1",review=gate["review"],prerequisite=gate["release"],
                              clean=h(gate),previous=h(gate),command=obs.stamp["command"])
            obs.stamp["sha256"]=c.digest(x.wire(obs.result))
    return report


class Incremental(unittest.TestCase):
    def counters(self,loss=0):
        import test_b1_edit as sample
        roles=sample.e.roles(*sample.fixture())
        observations=list(map(sample.observation,roles))
        for r,o in zip(roles,observations,strict=True):
            if (r["case"],r["output"],r["arm"])==("edit-b","repeat","warm-lake"):
                v=o["view"]
                for costs in (v["parent"]["costs"],v["totals"]):
                    costs["raw"]-=loss
                    costs["elaboration"]-=loss
                v["span"]-=loss
        return sample.e.reduce_series(roles,observations)

    def test_incremental(self):
        report=self.counters()
        result=x.outcomes.incremental_outcome(report)
        self.assertEqual(result["counters"],h(report))
        self.assertTrue(result["met"])
        self.assertEqual(result["failed"],[])
        self.assertEqual(len(result["comparisons"]),8)
        # One trial loses. The median of paired differences is still one.
        self.assertEqual(result["comparisons"][0]["median"],{"steps":6,"totals.elaboration":1})
        self.assertLess(report["comparisons"][8]["median"]["totals.elaboration"],0)

    def test_zero_and_negative(self):
        for loss in (1,2):
            result=x.outcomes.incremental_outcome(self.counters(loss))
            self.assertFalse(result["met"])
            self.assertEqual(result["failed"],[dict(case="edit-b",output="repeat",control="warm-lake",
                                                     metrics=["totals.elaboration"])])
            self.assertEqual(result["comparisons"][-1]["median"]["totals.elaboration"],1-loss)

    def test_incomplete_and_crossed(self):
        for corrupt in (lambda r:r["observations"].pop(),
                        lambda r:r["comparisons"].pop(6),
                        lambda r:r["comparisons"].__setitem__(4,r["comparisons"][0]),
                        lambda r:r["comparisons"][0]["pairs"].pop(),
                        lambda r:r["comparisons"][1]["pairs"].reverse(),
                        lambda r:r["comparisons"][3]["pairs"][0].update(
                            target=r["comparisons"][4]["pairs"][0]["target"]),
                        lambda r:r["comparisons"][8].update(omittedFromParentTrace=[])):
            report=self.counters()
            corrupt(report)
            with self.assertRaises(ValueError):
                x.outcomes.incremental_outcome(report)

    def test_changed_costs(self):
        for corrupt in (lambda r:r["comparisons"][0]["median"].update(steps=0),
                        lambda r:r["comparisons"][0]["pairs"][0]["difference"].update({"totals.elaboration":True}),
                        lambda r:r["comparisons"][0].update(strictlyPositive=False),
                        lambda r:r["observations"][0]["totals"].update(elaboration=1),
                        lambda r:r["observations"][0].update(steps=True),
                        lambda r:r.update(editMediansPositive=False)):
            report=self.counters()
            corrupt(report)
            with self.assertRaises(ValueError):
                x.outcomes.incremental_outcome(report)


class Completion(unittest.TestCase):
    def setUp(self):
        self.ctx,self.jobs=fixture()

    def reject(self,fragment):
        self.assertRaisesRegex(ValueError,fragment,seal,self.ctx,self.jobs)

    def item(self,k):
        return next(r.checked for r in self.ctx.readings if r.checked.owner==k)

    def test_full(self):
        d=seal(self.ctx,self.jobs)
        self.assertFalse(d["acceptance"] or d["decision"]["eligible"])
        self.assertEqual(d["observed"]["executed"]+20,d["costs"]["attempts"])
        self.assertEqual(d["reservations"],len(d["account"]["keys"])+2)
        self.assertEqual(len(d["account"]["joins"]["joins"]),20)
        self.assertEqual(d["account"]["keys"]["workflow1"]["owner"],"workflow")
        # A compact protocol fixture has no full public rows. Its command count proves no outcome.
        outcomes=d["account"]["outcomes"]
        self.assertEqual(set(outcomes),set("1234567")|{"integrated","theorem/joint","theorem/transport",
                                                       "theorem/reuse","shared"})
        self.assertEqual({v["status"] for v in outcomes.values()},{"incomplete"})
        self.assertTrue(outcomes["3"]["details"]["met"])

    def test_zero_gain_is_not_a_pass(self):
        d=seal(*fixture(loss=1))
        result=d["account"]["outcomes"]["3"]
        self.assertEqual(result["status"],"failed")
        self.assertIn("paired-medians",result["failed"])
        self.assertEqual(result["details"]["failed"][0]["metrics"],["totals.elaboration"])
        self.assertEqual(len(d["account"]["joins"]["joins"]),20)
        self.assertFalse(d["acceptance"])

    def test_group(self):
        self.item("workflow").children.reverse()
        self.reject("projection")

    def test_lost_control(self):
        self.item("driver-tests").result["summaries"].pop()
        self.reject("method count")

    def test_repeated_receipt(self):
        self.ctx.outer["stamps"]["registry"]["sha256"]=self.ctx.historical["receipts"][0][1]
        self.reject("counted twice")

    def test_forged_slot(self):
        self.item("workflow").children[1]["evidence"]=["items",0]
        self.reject("duplicate child")

    def test_omission(self):
        self.ctx.table["unresolved"].append("new/missing")
        self.reject("whole resolver")

    def test_partial(self):
        missed=self.item("workflow").children[0]
        missed.update(disposition="partial",replay=[])
        self.assertEqual(seal(self.ctx,self.jobs)["account"]["dispositions"]["partial"],1)

    def test_skipped(self):
        self.item("root-replays").result["result"]["aliases"]=1
        self.reject("skipped bodies")

    def test_join(self):
        self.ctx.edits["series"]["semantic"][0]["arms"].reverse()
        self.reject("consumed arm")

    def test_crossed(self):
        self.ctx.decision["owners"].reverse()
        self.reject("decision boundary")

    def test_prefix_order(self):
        self.ctx.table["jobs"].reverse()
        self.reject("ordered projection")

    def test_wrong_revision(self):
        self.ctx.custody["tree"]="8"*40
        self.reject("isolation scope")

    def test_bad_charge(self):
        self.ctx.outer["total"]["attempts"]+=1
        self.reject("unique outer costs")

    def test_paired(self):
        self.ctx.decision["pairedStamps"]["unreserved"]=h("trial")
        self.reject("paired observations")

    def test_changed_effort(self):
        self.ctx.impact.result["ledgers"]=["different"]
        self.reject("source price drift")

    def test_changed_legacy(self):
        self.item("legacy/effort").result["artifacts"]=h("other")
        self.reject("source price drift")

    def test_assistance(self):
        self.ctx.decision["assisted"]=h("other")
        self.reject("assistance chain")

    def test_retained(self):
        item=self.ctx.readings[0]
        a=item.checked
        prior=dict(review=self.ctx.approved["review"],run=self.ctx.outer["run"],clock=self.ctx.outer["clock"],
                   original=a.stamp,reader=a.reader,checked=h(a.result),continuation=h("continued"))
        self.ctx.readings[0]=replace(item,retained=prior)
        report=seal(self.ctx,self.jobs)
        self.assertEqual(report["observed"]["retained"],1)
        self.assertEqual(sum(report["observed"].values()),len(self.ctx.readings)+2)

    def test_lost_release(self):
        self.item("first-seal").result.update(observation=h("different"))
        self.reject("first-seal handoff")

    def test_wrong_reuse(self):
        item=self.ctx.readings[0]
        self.ctx.readings[0]=replace(item,retained=dict(continuation=h("other")))
        self.reject("continuation")


if __name__=="__main__":
    unittest.main(verbosity=2)
