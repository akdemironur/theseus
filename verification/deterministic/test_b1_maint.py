"""Synthetic in-memory records. No imported launcher, first-pass data, file fixtures or subprocess."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_maint as m
from b1_maint import key as H


def stamp(d):
    return m.Approved(d,H(d))


def charge(name):
    return dict(receipt=H(name),lines=3,tokens=7,wallNs=1)


def release(f,h):
    m.same([f["status"],f["review"],H(f)],["checked-first-passes",h["review"],h["prerequisite"]],"first release")
    m.precedes((f["afterNs"],f["utcAfterNs"]),m.moment(h))


def fixture():
    src=dict(commit="1"*40,tree="2"*40)
    row=dict(id=m.ROW,phase=12,applications=list(m.CHANGES),edits=m.CHANGES,arms=list(m.ARMS),
             protocol="compare",input="interactive",controls=m.CONTROL,replay=m.ROLES,
             charge=["same-edits","manual-equivalents","repairs"])
    matrix=dict(launch=m.LAUNCH,rows=[row],protocols={"compare":dict(order="manifest",lane="serial",repeats=1)},
                cases={name:dict(cohort="transfer-edits") for name in m.CHANGES})
    slots={"slot/"+s["slot"]:s for s in m.c.slots(matrix,[])}
    jobs=m.scope(src,matrix,slots)
    plan=dict(roles={})
    attempts=[]
    for role in ("new-layout","new-owner","new-failure","new-client"):
        def add(name,*deps):
            f=role+"/"+name
            attempts.append(dict(role=role,id=name,kind=name.split(".")[1],record=H("record"+f),
                                 uses=[[d,None] for d in deps]))
            proofs[name]=dict(claim=H("claim"+f),script=H("script"+f),budget=H("budget"+f))
            deps_by_id[name]=[["source",H("source"+f)]]
            return name
        proofs,deps_by_id={},{}
        if role!="new-client":
            add("body.export",add("body.operation.example",add("body.view",add("body.import"))))
        for branch in (["combined"] if role=="new-client" else ["caller","boundary"]):
            def node(kind,*deps):
                return add(branch+"."+kind,*deps)
            client=node("client",node("import"))
            deps=["external/new-layout","external/new-owner"] if branch=="combined" else ["body.export"]
            link=node("link",client,*[node("install."+str(i),d) for i,d in enumerate(deps)])
            node("audit",link,node("witness",link),node("adequacy",link))
        plan["roles"][role]=dict(roles=dict(interface=H(role)),proofs=proofs,dependencies=deps_by_id)
    first=dict(revision=src["commit"],tree=src["tree"],review=H("review"),afterNs=2,utcAfterNs=2,
               plan=H(plan),status="checked-first-passes",attempts=attempts,
               denominator={role:H("id"+role) for role in plan["roles"]},acceptance=False,transferCredit=0,blindCredit=0)
    materials,edits={},{}
    for label in m.LABELS:
        case,kind=label.split("/")
        r,nodes=m.graph(first,plan,case)
        source=r+".hpp"
        original={source:b"before","common.hpp":b"shared"}
        edited={**original,source:kind.encode()}
        materials[label]=dict(original=original,edited=edited)
        digests={state:{k:m.c.digest(v) for k,v in files.items()} for state,files in materials[label].items()}
        reads={name:[source] if name==r+"/body.import" else ["common.hpp"]
               for name,node in nodes.items() if node["kind"]=="import"}
        arms={}
        for arm in m.ARMS:
            gap=kind=="temporary" and arm=="B0"
            arms[arm]=dict(revision=m.LAUNCH if arm=='B0' else src['commit'],implementation=H(arm),reader=H("reader"+arm),support=H("support"+arm),
                            scripts={k:v["script"] for k,v in nodes.items()},commands={a:H([a,arm]) for a in m.ACTIONS},
                            gap=H("missing") if gap else None,manual=charge("hand") if gap else None)
        contract=kind=="contract-change"
        claims={k:v["claim"] for k,v in nodes.items()}
        if contract:
            claims[r+"/body.operation.example"]=H("revised")
        edits[label]=dict(**digests,id=first["denominator"][r],source=H("source"+r+"/body.import"),reads=reads,
                          claims=claims,oldView=H(r),newView=H(kind if contract else r),oldEffect=H("old"),
                          newEffect=H(kind if kind in ("failure-point","changed-destructor") else "old"),
                          user=charge(label),controls={k:H(k) for k in m.CONTROL},arms=arms)
    approval=dict(schema=m.SCHEMA+"/review",review=first["review"],prerequisite=H(first),atNs=3,utcAtNs=3,
                  authority=H("reviewer"),edits=edits)
    return src,jobs,list(slots.values()),first,plan,approval,materials


def opening(f,i=0):
    src,jobs,slots,first,plan,approval,materials=f
    start=10+10000*i
    header=dict(review=first["review"],prerequisite=H(first),approval=H(approval),command=H(jobs[i]),
                startNs=start,utcStartNs=start)
    return src,jobs[i],slots[i],first,plan,stamp(approval),header,materials[m.LABELS[i//2]]


def clock(t):
    return dict(startNs=t,utcStartNs=t,endNs=t+1,utcEndNs=t+1,userUs=2,systemUs=1,peakKiB=3)


def batch(ctx,index,scripts,t,fault=None):
    serial=m.recipe(ctx,index,scripts)
    q=next(serial)
    records=[]
    while True:
        act=q["action"]
        outcome=("rejected" if act in m.CONTROL else "invalidated" if act=="invalidate" else "proved")
        reason=act if outcome!="proved" else None
        hb={k:1 for k in m.cost.COSTS}
        hb["raw"]=3
        run=dict(**clock(t),revision=q['revision'],implementation=q['implementation'],command=q["command"],inputs=q["inputs"],uses=H(q["uses"]),
                 exit=0,bytes=16,hb=hb,unavailable=None,logs=H(["logs",q]))
        if q["blocked"]:
            outcome,reason,run="blocked",q["blocked"],None
        elif fault and act==fault and "operation" in q["target"]:
            outcome,reason="miss",("stale-hit" if act=="invalidate" else "proof")
            run.update(exit=1,hb=None,unavailable=H("reason"))
            fault=None
        ok=outcome=="proved"
        artifact=q["candidate"] if ok and act=="unchanged" else H(["proof",q]) if ok else None
        e=dict(reader=ctx["profile"]["reader"],request=H(q),state=outcome,reason=reason,execution=run,
               evidence=H(["observed",q]),artifact=artifact,audit=H(["audit",q]) if outcome not in ("miss","blocked") else None,
               diagnostics=H(["message",q]),established=q["claim"] if ok else None)
        records.append(stamp(e))
        t+=1
        try:
            q=serial.send(artifact)
        except StopIteration:
            return records


def materialize(f,i=0,fault=None):
    args=opening(f,i)
    ctx=m.prepare(*args)
    scripts=ctx["profile"]["scripts"].copy()
    t=m.moment(ctx["header"])
    before=batch(ctx,0,scripts,t[0],fault)
    report,t=m.pass_report(ctx,0,scripts,before,t,set())
    target=ctx["role"]+"/body.operation.example"
    item=dict(target=target,before=scripts[target],after=H(["repair",i]),cost=charge(i))
    action=stamp(dict(prior=H(report),scope=ctx["scope"],reader=ctx["profile"]["reader"],
                      atNs=t[0],utcAtNs=t[1],revisions=[item],authority=H(["helper",i])))
    scripts[target]=item["after"]
    after=batch(ctx,1,scripts,t[0]+2)
    ledger,tail=m.ledger(ctx,[before,after],[action])
    packet=m.projection(ctx,ledger)
    reply=m.attest(ctx["slot"],packet)
    anchor=dict(**clock(tail[0]),command=ctx["header"]["command"],stdin=m.c.digest(m.wire(packet)),
                stdout=m.c.digest(m.wire(reply)),stderr=m.c.digest(b""),exit=0)
    return (*args,[before,after],[action],anchor,m.stamp(m.close(ctx,ledger,tail,anchor)))


class Handoff(unittest.TestCase):
    def test_first_graph(self):
        from test_b1_first import Fixture
        fixture=Fixture().all()
        first=fixture.release()
        plan=fixture.plan.manifest
        header=dict(review=first["review"],prerequisite=H(first),startNs=first["afterNs"],
                    utcStartNs=first["utcAfterNs"])
        m.require_first(first,header)
        self.assertRaises(ValueError,m.require_first,first,dict(header,startNs=first["afterNs"]-1))
        for change in m.CHANGES:
            role,graph=m.graph(first,plan,change)
            if change=="change-failure":
                self.assertEqual({k.split("/")[0] for k in graph},{"new-failure"})
                continue
            self.assertIn(role,{"new-layout","new-owner"})
            deps={"new-client/combined.link"}
            for name in reversed(graph):
                if name in deps:
                    deps.update(graph[name]["needs"])
            self.assertTrue({"new-layout/body.export","new-owner/body.export","new-client/combined.client"}<=deps)


class Maintenance(unittest.TestCase):
    def setUp(self):
        mock=patch.object(m,"require_first",release)
        mock.start()
        self.addCleanup(mock.stop)
        self.f=fixture()

    def test_pairs(self):
        jobs=self.f[1]
        self.assertEqual(len({H(j) for j in jobs}),14)
        self.assertEqual([j['revision'] for j in jobs],[m.LAUNCH,self.f[0]['commit']]*7)
        reviewed=[m.check(*materialize(self.f,i)) for i in range(14)]
        table=m.paired(jobs,reviewed)
        self.assertEqual([row["label"] for row in table["rows"]],m.LABELS)
        self.assertEqual(table["matched"],6)
        self.assertEqual(table["matchedBefore"],6)
        self.assertFalse(table["acceptance"])
        self.assertTrue(table["rows"][3]["comparisons"][0]["manual"])
        self.assertTrue(reviewed[-1].data["changedClaims"])
        audit=reviewed[0].data["inspection"]["after"]
        self.assertIn("new-layout/body.operation.example",audit["invalidated"])
        self.assertIn("new-client/combined.client",audit["unchanged"])
        self.assertIn("new-client/combined.link",audit["relinked"])
        self.assertEqual(len(audit["fresh"]),len(reviewed[0].data["claims"]))
        self.assertRaises(ValueError,m.paired,jobs,reviewed[:-1])
        self.assertRaises(ValueError,m.paired,jobs,reviewed[::-1])
        changed=stamp(dict(reviewed[1].data,scope=H("other")))
        self.assertRaisesRegex(ValueError,"same-task",m.paired,jobs,[reviewed[0],changed,*reviewed[2:]])

    def test_failures(self):
        record=m.check(*materialize(self.f,fault="rebuild")).read()
        first=record["inspection"]["before"]
        self.assertFalse(first["complete"])
        self.assertGreater(len(first["failures"]),1)
        self.assertGreater(first["costs"]["commands"],0)
        self.assertEqual(first["costs"]["missingCounters"],1)
        self.assertTrue(record["inspection"]["after"]["complete"])
        hit=m.check(*materialize(self.f,fault="invalidate")).read()
        self.assertTrue(hit["inspection"]["before"]["staleHits"])
        self.assertFalse(hit["complete"])

    def test_preflight(self):
        args=opening(self.f)
        header=args[6]
        for k,v in (("startNs",1),("utcStartNs",2),("approval",H("other")),("prerequisite",H("bad"))):
            self.assertRaises(ValueError,m.prepare,*args[:6],dict(header,**{k:v}),args[7])
        args[7]["edited"]["common.hpp"]=b"stale"
        self.assertRaisesRegex(ValueError,"material",m.prepare,*args)

    def test_crossed(self):
        f=self.f
        for mutation in ("stale","view","reads","contract","caller","manual","effect","source"):
            copy=deepcopy(f)
            edits=copy[5]["edits"]
            first=edits[m.LABELS[0]]
            if mutation=="stale":
                first["edited"]=first["original"]
            elif mutation=="view":
                first["newView"]=H("replacement")
            elif mutation=="reads":
                first["reads"]["new-layout/body.import"]=["common.hpp"]
            elif mutation=="contract":
                edits[m.LABELS[-1]]["claims"]=edits[m.LABELS[-2]]["claims"]
            elif mutation=="caller":
                first["arms"]["B1"]["scripts"]["new-client/combined.client"]=H("rewritten")
            elif mutation=="manual":
                edits[m.LABELS[3]]["arms"]["B0"]["manual"]=None
            elif mutation=="effect":
                edits[m.LABELS[4]]["newEffect"]=H("old")
            else:
                first["source"]=H("different")
            with self.subTest(mutation=mutation):
                self.assertRaises(ValueError,m.prepare,*opening(copy))

    def test_role_bindings(self):
        args=materialize(self.f)
        ctx=m.prepare(*args[:8])
        before,after=args[8]
        self.assertRaises(ValueError,m.ledger,ctx,[before],[])
        self.assertRaisesRegex(ValueError,"incomplete proof",m.ledger,ctx,[before,after[:-1]],args[9])
        for i,field,value in ((0,"reason",m.CONTROL[1]),(3,"state","invalidated"),(3,"reader",H("other reader")),
                              (3,"established",H("another proof")),(4,"evidence",before[3].data["evidence"]),
                              (4,"request",H("alternate"))):
            mutated=before.copy()
            mutated[i]=stamp(dict(before[i].data,**{field:value}))
            self.assertRaises(ValueError,m.ledger,ctx,[mutated,after],args[9])
        receipt=args[-1].copy()
        receipt["sha256"]=H("different")
        self.assertRaisesRegex(ValueError,"authenticated owner",m.check,*args[:-1],receipt)

    def test_slot_isolation(self):
        args=opening(self.f)
        self.assertRaisesRegex(ValueError,"reservation",m.prepare,args[0],self.f[1][1],*args[2:])
        doc=deepcopy(args[5].data)
        doc["edits"][m.LABELS[-1]]["arms"]["B0"]["revision"]=args[0]["commit"]
        self.assertRaisesRegex(ValueError,"implementation revision",m.prepare,*args[:5],stamp(doc),
                               dict(args[6],approval=H(doc)),args[7])
        self.assertRaisesRegex(ValueError,"reviewed bytes",m.prepare,*args[:5],m.Approved(doc,args[5].pin),*args[6:])

    def test_repair_and_counters(self):
        args=materialize(self.f)
        ctx=m.prepare(*args[:8])
        action=deepcopy(args[9][0].data)
        caller="new-client/combined.client"
        action["revisions"][0].update(target=caller,before=ctx["roots"][caller]["script"])
        self.assertRaisesRegex(ValueError,"caller rewrite",m.ledger,ctx,args[8],[stamp(action)])
        event=deepcopy(args[8][0][0].data)
        event["execution"]["hb"]["raw"]=5
        args[8][0][0]=stamp(event)
        self.assertRaisesRegex(ValueError,"partition",m.check,*args)


if __name__=="__main__":
    unittest.main(verbosity=2)
