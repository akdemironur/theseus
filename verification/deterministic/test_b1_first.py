"""Synthetic, process-free first-pass boundary tests. No live ledger or policy input."""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import sys
import unittest
from unittest.mock import patch


def forbid(event,args):
    if event in {"subprocess.Popen","os.exec","os.spawn","os.fork","os.system","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(forbid)
sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_first as f
from b1_first import c, s, key, draw


def policy():
    rows=[]
    for name,participants,replay,level in (
        ("providers",s.LIBS,"view operation provider sequence client link adequacy witness",1),
        ("combined-transfer",[s.CLIENT],"client link adequacy witness",0),
        ("loop-transfer",s.LOOPS,"law invariant rank operation link witness",3)
    ):
        rows.append(dict(id=name,applications=participants,protocol="first",input=f.TIER[level],
                         replay=replay.split(),arms=["presealed" if name=="combined-transfer" else "first-attempt"],
                         controls=["audit:example","report:example"]))
    return dict(rows=rows,protocols={"first":dict(order="manifest",lane="sealed",repeats=1)},
                cases={n:dict(cohort="synthesis" if n in s.LOOPS else "transfer") for n in f.ROLES})


def clock(t):
    return dict(startNs=t,endNs=t+2,utcStartNs=t+10000,utcEndNs=t+10002,userUs=1,systemUs=2,peakKiB=3)


def custody(job,head,records,role,t):
    statement=dict(role=role,records=records,opening=key(head),diagnosticsReleased=False,inspections=0,
                   authority=key([role,"escrow"]),vault=key([role,"vault"]))
    packet=f.projection(role,head,records,statement)
    anchor=dict(**clock(t),command=key(job),stdin=c.digest(f.wire(packet)),
                stdout=c.digest(f.wire(f.attest(role,packet))),stderr=c.digest(b""),exit=0)
    vault=f.Custody(statement,key(statement),anchor)
    receipt=f.close(job,head,records,(t-1,t+9999),vault,role)
    return vault,f.stamp(receipt)


class Fixture:
    def __init__(self):
        matrix=policy()
        self.slots={"slot/"+x["slot"]:x for x in c.slots(matrix,[])}
        self.src=dict(commit="a"*40)
        self.roster=f.scope(self.src,self.slots,matrix)
        self.approved={}
        self.packages={}
        for n in f.ROLES:
            def pin(k):
                return key([n,k])
            slot=self.slot(n)
            candidate=dict(id="id-"+n,fingerprints={"source":pin("text")},oracle=pin("oracle"),
                           family="family-"+n,contract=pin("contract"),selfAuthored=n==s.CLIENT)
            methods,helpers=[],[]
            if n in s.LIBS:
                extra={k:pin(k) for k in ("header","consumer","caller","boundaryCaller")}
                methods=[dict(name="f"+str(i),facets=[facet]) for i,facet in enumerate(sorted(f.FACETS|{"destructor"}))]
                helpers=[dict(branch="body",name="xtra")]
            elif n==s.CLIENT:
                extra=dict(script=s.SCRIPT,author="synthetic",allowed=pin("allowed"),
                           contracts={m:self.approved[m]["candidate"]["contract"] for m in s.LIBS[:2]})
            else:
                extra=dict(laws=pin("laws"),author="a",auditor="b",audit=pin("audit"),
                           noInvariant=True,noTransition=True)
            roles=dict(interface=pin("interface"),methods=methods,helpers=helpers,destructor=n in s.LIBS)
            proofs,dependencies={},{}
            for name,node in f.graph(n,roles,slot["controls"]).items():
                b,k=node["branch"],node["kind"]
                scope=[["source",pin("text")]]
                if b in ("caller","boundary"):
                    scope=[["source",extra["caller" if b=="caller" else "boundaryCaller"]],
                           ["header",extra["header"]],["contracts",candidate["contract"]]]
                elif b=="combined":
                    scope+=[["contracts",x] for x in extra["contracts"].values()]
                elif b=="loop":
                    scope.append(["law",extra["laws"]])
                elif b=="body":
                    scope.append(["representation",pin("repr")])
                spec={field:pin([name,field]) for field in "claim script recipe reader rules budget".split()}
                spec["unavailable"]={field:pin([name,field]) for field in f.TIER[1:3]} if b=="loop" else {}
                if name=="combined.client":
                    spec["script"]=s.SCRIPT
                if k=="law":
                    spec.update(script=extra["laws"],reader=extra["audit"])
                proofs[name]=spec
                dependencies[name]=scope
            self.packages[n]=dict(roles=roles,proofs=proofs,dependencies=dependencies)
            inputs=dict(slot=n,candidate=key(candidate),firstClass=slot["input"],extra=extra,
                        frozen={k:pin(k) for k in s.INPUTS.split()})
            self.approved[n]=dict(candidate=candidate,inputs=inputs)
        self.bind()
        self.t=111
        self.held={}

    def bind(self):
        for n,p in self.packages.items():
            self.approved[n]["inputs"]["frozen"].update({k:key(v) for k,v in p.items()})
        slots={k:draw.view(v["candidate"],v["inputs"]) for k,v in self.approved.items()}
        self.selection=dict(schema=draw.SCHEMA,status="checked-selection",revision=self.src["commit"],tree="b"*40,
                            review=key("review"),command=key("select"),journal=key("sealed selection"),slots=slots,
                            afterNs=100,utcAfterNs=10100,selfAuthored=["id-"+s.CLIENT],observation=key("obs"),
                            denominator={k:u["id"] for k,u in slots.items()},transferCredit=0,blindCredit=0,acceptance=False)
        manifest=dict(selection=key(self.selection),approved=key(self.approved),roles=self.packages,
                      atNs=110,utcAtNs=10110,authority=key("approval"))
        self.plan=f.Plan(manifest,key(manifest))

    def slot(self,n):
        return self.slots[self.roster[n]["keys"][0]]

    def preflight(self):
        f.preflight(self.roster,self.slots,self.selection,self.approved,self.plan)

    def one(self,n,miss=None,mutate=None):
        job=self.roster[n]
        header=f.opening(job,self.selection,n,self.t,self.t+10000)
        prior={x:y for x,y in self.held.items() if x in s.LIBS} if n==s.CLIENT else {}
        args=job,self.slot(n),self.selection,self.approved,self.plan,header,prior
        context=f.prepare(*args)
        available=dict(context["imports"])
        records=[]
        for i in range(len(context["tasks"])):
            request=f.next_target(context,i,available)
            name,t=request["target"],request["spec"]
            def pin(k):
                return key([n,name,k])
            self.t+=5
            state="blocked" if request["blocked"] else "miss" if name==miss else "proved"
            proved=state=="proved"
            step=None if state=="blocked" else dict(
                **clock(self.t-3),command=t["recipe"],visibility=key(t["visible"]),ruleTable=t["rules"],
                classUsed=t["actualClass"],repairs=0,attempts=1,exit=0 if proved else 1,
                stage="closed" if proved else "import",object=pin("obj") if proved else None,
                replay=pin("check") if proved else None,audit=pin("audit") if proved else None,
                proofFiles=pin("proof files"),actualInputs=key(request["imports"]),charge=pin("cost"))
            event=dict(request=key(request),authority=pin("attest"),validator=t["reader"],state=state,
                       sealedNs=self.t,utcSealedNs=self.t+10000,diagnostics=pin("private"),
                       failure=None if proved else pin("failure"),execution=step)
            if mutate:
                mutate(name,event)
            records.append(f.Validated(event,key(event)))
            available[name]=pin("obj") if proved else None
        self.t+=2
        vault,before=custody(job,header,[r.pin for r in records],n,self.t)
        self.t+=3
        self.held[n]=f.check(*args,records,vault,before)
        return self.held[n]

    def all(self,miss=None):
        self.preflight()
        for n in f.ROLES:
            self.one(n,(miss or {}).get(n))
        return self

    def release(self,change=None):
        ordered=[dict(role=n,observation=h.public["observation"],custody=h.public["custody"])
                 for n,h in self.held.items()]
        job=self.roster[f.SEAL]
        h=dict(command=key(job),review=self.selection["review"],selection=key(self.selection),
               plan=self.plan.pin,startNs=self.t,utcStartNs=self.t+10000)
        vault,before=custody(job,h,ordered,f.SEAL,self.t+2)
        if change:
            change(h,vault,before)
        return f.seal(self.roster,self.slots,self.selection,self.approved,self.plan,self.held,h,vault,before)


class First(unittest.TestCase):
    def test_descriptors_and_policy(self):
        g=Fixture()
        paths=[f.SELF,draw.SELF,c.BASE+"transfer/selection.py"]
        src=dict(g.src,files={k:dict(sha256=key(k)) for k in paths})
        fixed="keys revision lane condition policy".split()
        reserved={j["keys"][0]:{k:j[k] for k in fixed} for j in g.roster.values()}
        with patch.object(f,"__file__",str(f.ROOT/f.SELF)), patch.object(c,"policies",return_value=({},policy(),{})), \
             patch.object(draw.gate,"direct",return_value=None), \
             patch.object(draw.gate,"raw",side_effect=lambda p:key(str(p.relative_to(f.ROOT)))):
            desc=f.jobs("no-access",src,reserved,g.slots)
            self.assertEqual(desc,list(g.roster.values()))
            self.assertEqual(len({d["output"] for d in desc}),9)
            self.assertEqual([d["lane"] for d in desc],["sealed"]*8+["serial"])
            stale=deepcopy(g.slots)
            next(iter(stale.values()))["controls"].pop()
            self.assertRaises(ValueError,f.jobs,None,src,reserved,stale)
            reserved[f.SEAL]["revision"]="f"*40
            self.assertRaises(ValueError,f.jobs,None,src,reserved,g.slots)

    def test_first_passes(self):
        group=Fixture().all()
        self.assertEqual(list(group.roster),f.ROLES+[f.SEAL])
        for role,h in group.held.items():
            payload=f.wire(h.public)
            for hidden in ("miss","failure","proved","state","diagnostics","execution","object"):
                self.assertNotIn(('"'+hidden+'"').encode(),payload)
            self.assertEqual(h.public["role"],role)
        result=group.release()
        self.assertFalse(result["acceptance"])
        self.assertTrue(result["controlsPassed"])
        self.assertEqual(result["failures"],[])
        self.assertEqual(len(result["controls"]),16)
        self.assertEqual(result["costs"]["userUs"],len(result["attempts"])+16+9)
        self.assertEqual(result["denominator"],group.selection["denominator"])
        header=dict(review=result["review"],prerequisite=key(result),startNs=result["afterNs"],
                    utcStartNs=result["utcAfterNs"])
        f.require_seal(result,header)
        for patch in (dict(startNs=1),dict(utcStartNs=1),dict(prerequisite=key(group.selection))):
            with self.assertRaises(ValueError):
                f.require_seal(result,header|patch)

    def test_failure_is_retained_not_an_abort(self):
        n=s.LIBS[0]
        group=Fixture().all({n:"body.import",s.LOOPS[2]:"loop.import",s.LOOPS[3]:"control.negative.audit:example"})
        out=group.release()
        events={(r["role"],r["id"]):r for r in out["attempts"]}
        self.assertEqual(events[n,"body.import"]["state"],"miss")
        self.assertEqual(events[n,"body.helper.xtra"]["state"],"blocked")
        for path in ("caller","boundary"):
            self.assertEqual(events[n,path+".client"]["state"],"proved")
            self.assertEqual(events[n,path+".link"]["state"],"blocked")
        self.assertEqual(events[s.CLIENT,"combined.client"]["state"],"proved")
        self.assertEqual(events[s.CLIENT,"combined.install.1"]["state"],"proved")
        self.assertEqual(events[s.CLIENT,"combined.link"]["blockedBy"],["combined.install.0"])
        self.assertIn(events[s.LOOPS[2],"loop.operation"],out["failures"])
        self.assertFalse(out["controlsPassed"])
        self.assertEqual(out["costs"]["userUs"],sum(e["execution"] is not None for e in events.values())+16+9)
        self.assertEqual(out["transferCredit"],0)

    def test_relink_uses_the_public_proof(self):
        group=Fixture().all()
        uses={e["id"]:e["uses"] for e in group.held[s.CLIENT].events}
        self.assertEqual(uses["combined.client"],[["combined.import",group.held[s.CLIENT].artifacts["combined.import"]]])
        for i in range(2):
            n=s.LIBS[i]
            self.assertEqual(uses["combined.install."+str(i)],
                             [["external/"+n,group.held[n].artifacts["body.export"]]])
        self.assertEqual(uses["combined.link"][0][1],group.held[s.CLIENT].artifacts["combined.client"])
        self.assertRaises(ValueError,Fixture().one,s.CLIENT)

    def test_visibility_precommitted(self):
        n=s.LIBS[0]
        cases=[
            lambda p:p[n]["dependencies"]["caller.client"].append(["model",key("x")]),
            lambda p:p[n]["dependencies"]["body.operation.f0"].append(["model",key([n,"oracle"])]),
            lambda p:p[n]["dependencies"]["caller.client"].append(["header",key([n,"text"])]),
            lambda p:p[s.CLIENT]["proofs"]["combined.client"].update(script=key("different")),
            lambda p:p[s.CLIENT]["dependencies"]["combined.import"].append(["source",key("other")]),
            lambda p:p[s.LOOPS[3]]["proofs"]["loop.law"].update(reader=key("different")),
            lambda p:p[s.LOOPS[1]]["proofs"]["loop.rank"].update(unavailable={}),
            lambda p:p[n]["proofs"].pop("body.helper.xtra"),
            lambda p:p[n]["roles"]["methods"].pop(),
            lambda p:p[n]["proofs"].pop("boundary.link"),
            lambda p:p[n]["dependencies"]["body.view"].append(["handwritten",key("x")]),
        ]
        for change in cases:
            group=Fixture()
            change(group.packages)
            group.bind()
            with self.assertRaises(ValueError):
                group.preflight()

    def test_retained_escrow(self):
        n=s.LIBS[0]
        group=Fixture().all()
        for change in (
            lambda h:h[n].events[0].update(kind="operation"),
            lambda h:h[n].events[0].update(state="miss"),
            lambda h:h[n].events.pop(),
            lambda h:h[n].public.update(observation=key("x")),
            lambda h:h[n].custody.statement.update(inspections=1),
            lambda h:h[n].custody.anchor.update(exit=1),
            lambda h:h[n].artifacts.update({"body.export":key("wrong")}),
            lambda h:h.pop(s.LOOPS[0]),
            lambda h:h.update({s.LOOPS[1]:h[s.LOOPS[0]]})
        ):
            changed=deepcopy(group)
            change(changed.held)
            with self.assertRaises(ValueError):
                changed.release()
        for change in (
            lambda h,v,b:h.update(startNs=1),
            lambda h,v,b:b.update(sha256=key("x")),
            lambda h,v,b:v.statement.update(diagnosticsReleased=True)
        ):
            with self.assertRaises(ValueError):
                group.release(change)

    def test_chronology(self):
        group=Fixture()
        for n in f.ROLES:
            group.one(n)
            if n==s.LOOPS[1]:
                group.t-=5
        group.t+=5
        with self.assertRaises(ValueError):
            group.release()
        group=Fixture()
        for n in [*s.LIBS,s.CLIENT,*reversed(s.LOOPS)]:
            group.one(n)
        self.assertRaises(ValueError,group.release)

    def test_single_try(self):
        n=s.LIBS[0]
        for patch in (
            lambda e:e["execution"].update(repairs=1),
            lambda e:e["execution"].update(attempts=2),
            lambda e:e["execution"].update(actualInputs=key(["fake"])),
            lambda e:e["execution"].update(visibility=key("wrong")),
            lambda e:e["execution"].update(replay=None),
            lambda e:e["execution"].update(exit=True),
            lambda e:e["execution"].update(classUsed="interactive"),
            lambda e:e["execution"].update(utcStartNs=1),
            lambda e:e.update(state="blocked",execution=None,failure=key("invented")),
            lambda e:e.update(authority=None),
            lambda e:e.update(validator=key("not-reviewed")),
            lambda e:e.update(validator=None)
        ):
            with self.assertRaises(ValueError):
                Fixture().one(n,mutate=lambda k,e:patch(e) if k=="caller.link" else None)
        with self.assertRaises(ValueError):
            Fixture().one(n,"body.import",lambda k,e:e.update(failure=None) if k=="body.import" else None)

    def test_missing_authority_and_prior(self):
        group=Fixture()
        group.plan=replace(group.plan,pin=key("unpublished"))
        self.assertRaises(ValueError,group.preflight)
        group=Fixture()
        group.roster[s.LIBS[1]]["argv"].append("arbitrary")
        self.assertRaises(ValueError,group.one,s.LIBS[1])
        group=Fixture()
        group.selection["denominator"].pop(s.LOOPS[3])
        self.assertRaises(ValueError,group.preflight)
        group=Fixture()
        group.one(s.LIBS[0])
        self.assertRaises(ValueError,group.release)


if __name__=="__main__":
    unittest.main()
