"""Adjudicate the fixed public outcomes from the delivery reader's live projections."""
from dataclasses import dataclass

import b1_coverage as c
from b1_barrier import integer, same, sha
from b1_coverage import key, need


@dataclass(frozen=True)
class Inspection:
    """An independent handoff for obligations outside the individual process readers."""
    scope: str
    findings: dict


def inspect_scope(revision, review, tag, evidence, requested, inspection):
    """Bind the provenance audit to exactly the observations it concerns."""
    scope = key([revision, review, tag, evidence, requested])
    if inspection is None:
        return dict(scope=scope, missing=requested, failed=[], findings=None)
    need(isinstance(inspection, Inspection), "independent inspection")
    same(inspection.scope, scope, "inspection scope")
    findings = inspection.findings
    same(sorted(findings), sorted(requested), "inspection coverage")
    for item in findings.values():
        c.fields(item, "report met")
        sha(item["report"])
        need(type(item["met"]) is bool, "inspection judgment")
    return dict(scope=scope, missing=[], failed=[n for n in requested if not findings[n]["met"]],
                findings=key(findings))


def overlap(w):
    a,b = w["first"],w["second"]
    same([a["batch"],a["exit"],b["exit"]],[b["batch"],0,0],"overlap batch")
    need(len({integer(r[f],1) for r in (a,b) for f in ("pid","worker")})==4 and
         all(a[f]!=b[f] for f in ("job","output","identity","log")), "overlap workers")
    ns = min(integer(r["alive_ns"],1) for r in (a,b)) - max(integer(r["exec_ns"],1) for r in (a,b))
    same(integer(w["overlap_ns"],1), ns, "common kernel window")
    return dict(nanoseconds=ns,jobs=[r["job"] for r in (a,b)])


def composition(row, slots, result):
    same([result["schema"],result["row"]],["theseus.b1-substitution/1",row],"composition reader")
    evidence=result["conclusions"]
    ledger=evidence["owners"]
    same(sorted(ledger),["A","B","Both","broken"] if row=="composition" else ["A","C"],"provider evidence")
    need(all(ledger.values()),"empty provider")
    for s,r in zip(slots,evidence["ordered"],strict=True):
        same([r[k] for k in ("slot","case","arm")],[s[k] for k in ("slot","case","arm")],"library arm")
        same(sorted(r["controls"]),sorted(s["controls"]),"library controls")
        label={"api-a":"A","api-b":"B","combined":"Both","candidate":"C"}[s["case"]]
        names={n for _,_,n in ledger[label]}
        for f in ("methods","links","observations"):
            need(r[f] and set(r[f])<=names,"library "+f)
        if label=="Both":
            method="prefix" if s["arm"]=="prefix-rebuild" else "manual"
            for f,ns in (("links","ShiftRoutes"),("observations","ShiftResults")):
                same(r[f],[ns+"."+method+suffix for suffix in ("AB","BA")],"both include orders")
            need("ShiftResults.sameTrace" in names,"missing common trace")
    return key(evidence)


def specifications(slots, projected, result):
    same([result["schema"],result["proofControl"]],
         ["theseus.b1-specification/2","Debit.noWrongObservation"],"specification controls")
    checked,notices=[],0
    unresolved=[]
    for (k,s),a in zip(slots.items(),result["arms"],strict=True):
        same([a["key"],a["receipt"]],[k,projected[k]["receipt"]],"specification receipt")
        integer(a["acknowledgements"],1)
        expected={}
        if s["case"]=="unique" and s["arm"] in ("mutate-body","equivalent"):
            expected=dict(OwnedCover=3,OwnedProgram=2,OwnedCorrect=8,OwnedTotal=3)
        same({n:len(v) for n,v in a["assumptions"].items()},expected,"specification assumptions")
        states=set()
        for q in a["reports"]:
            if q["checked"] is True:
                checked.append(q["theorem"])
                states.add(q["status"])
            else:
                same(q["checked"],False,"notice")
                notices+=1
        if s["arm"]=="original":
            need("executionWitness" in states,"missing execution")
            if s["case"]=="debit":
                need({"inconsistencyProved","excludedInput","permissionOnly","unreachableWithSibling"}<=states,
                     "incomplete debit evidence")
        elif s["arm"]=="equivalent":
            if "equivalentObservations" not in states:
                need(any(q["status"]=="unknownEquivalence" for q in a["reports"]),"equivalence control")
                unresolved.append(k)
        else:
            need("contractCounterexample" in states,"undistinguished mutation")
    same([result["checked"],result["notices"],len(set(checked))],[len(checked),notices,len(checked)],
         "specification counts")
    return dict(proofs=len(checked),notices=notices,unresolvedEquivalence=unresolved)


def installations(slots, projected, reader):
    peers={}
    schemas={"plain-lake":"theseus.b1-plain-lake/1","source-package":"theseus.b1-source-package/2"}
    for k,s in slots.items():
        if not s:
            continue
        case,arm=s["case"],s["arm"]
        r=reader(k)
        same([r[f] for f in ("schema","key","case","observation","status","individuallyFresh","ordinaryCredits")],
             [schemas[arm],k,case,projected[k]["receipt"],"checked-observations",False,0],"package receipt")
        need(r["normal"] and r["claims"] and r["moduleAcknowledgements"],"package coverage")
        peers.setdefault(case,{})[arm]=[r[f] for f in ("target","installationOrder","includeOrders",
            "normal","claims","children","moduleAcknowledgements")]
    for pair in peers.values():
        same(pair["plain-lake"],pair["source-package"],"installation comparison")
    return {case:key(pair["source-package"]) for case,pair in peers.items()}


def workflow(slots, projected, result):
    same(result["schema"],"theseus.b1-workflow/1","workflow reader")
    same([[a["key"],a["arm"]] for a in result["arms"]],
         [[k,s["arm"]] for k,s in slots.items() if s["row"]=="workflow"],"workflow arms")
    same(result["arms"][1]["stages"],["rebuild"],"separate reconstruction")
    need(result["arms"][0]["stages"][-1:]==["graph-Edit-replay"] and
         result["shared"][:1]==["bad"],"ordered workflow checks")
    for k,s in slots.items():
        if s["row"]=="packages":
            detail=result["prerequisites"][k]
            same([detail["key"],detail["case"],detail["observation"],key(detail)],
                 [k,s["case"],projected[k]["receipt"],projected[k]["result"]],"package handoff")
    cmp=result["comparison"]
    same([n for n,_ in cmp["priorObjects"]],["OwnerDestroy","Reset","Replace","OwnerTransfer","OwnerProvider"],
         "retained B modules")
    need(len({sha(d) for _,d in cmp["priorObjects"]})==5 and cmp["changedSources"] and
         cmp["changedNative"] and cmp["claims"] and cmp["mismatch"],"relink evidence")
    return dict(omittedMs=integer(cmp["omittedMs"]),revalidationMs=integer(cmp["revalidationMs"]),
                retained=cmp["priorObjects"],comparison=key(cmp))


def invocation_outcome(rows):
    """Only the ten base rows from an authenticated b1_invoke.check, in matrix order."""
    matrix=c.policies()[1]
    slots=[s for s in c.slots(matrix,[]) if s["row"]=="invoke"]
    profiles={
        "award":("Award","specification-only",42,180,"Theseus.Library.Tutorial.program","Theseus.Library.Tutorial.library",[]),
        "erase":("Erase","domain-assisted",17,400,"InvokeCases.erase","InvokeCases.erase",[]),
        "queue":("Queue","domain-assisted",0,1200,"Theseus.Library.Queue.clientA","Theseus.Library.Queue.library",["CircularView"]),
        "unique":("Unique","domain-assisted",20,1200,"Theseus.Library.Unique.programB","Theseus.Library.Unique.library",["PointerView"]),
        "combined":("CombinedAB","contract-only",7,512,"Pair.clientAB","Pair.ab",["Region","PairScope","Cursor","Compose"])}
    providers={
        "queue":["Theseus.Applications.Bounded."+n for n in "construct pop size destroy".split()],
        "unique":["Theseus.Applications.Owner."+n for n in "empty adopt move observe replaceWith assign selfAssign destroy".split()],
        "combined":["Combined.Install.specAB","Outer.lifeAB","@Outer.stableAB","Outer.zeroAB",
                    "Eq.refl Outer.lifeAB.installed.constantFloor","Owner.Native.combinedAB.ops",
                    "Combined.Install.active Owner.Native.abIds.field","Combined.Install.destroyAB","provideAB"]}
    arms={"explicit-file":"explicit","one-invocation":"invoke"}
    same([[s["case"],s["arm"]] for s in slots],[[n,a] for n in profiles for a in arms],"invoke order")
    need(type(rows) is list and len(rows)==10,"ten invocation observations")
    results=[]
    for i,(s,row) in enumerate(zip(slots,rows,strict=True)):
        name,arm=s["case"],s["arm"]
        root,level,answer,fuel,program,header,support=profiles[name]
        worker="ScopeCombined" if name=="combined" else root
        parts=["caller","selected",*(["lookup","linked"] if name=="combined" else ["body","linked","lookup"]),"witness"]
        exports={worker:[]}
        if name in providers:
            parts.append("installed")
            exports["Install"+worker]=providers[name]
        names=["InvokeCases."+root+"."+n for n in parts+["verified","safe","outcome"]]
        need(type(row) is dict and type(row.get("exports")) is dict,"invoke record")
        raw=row["exports"]
        same(sorted(raw),sorted(exports),"invoke workers")
        for w,expected in exports.items():
            item=raw[w]
            c.fields(item,"dependencyDigest invocationLine declarations providers")
            same(item["providers"],expected,"provider boundary")
            need(type(item["invocationLine"]) is int and item["invocationLine"]>0,"command site")
            for pin in (item["dependencyDigest"],item["declarations"]):
                sha(pin)
        same(row,dict(key="slot/"+s["slot"],case=name,arm=arm,worker=arms[arm],matrixInput=s["input"],
                      profileInput=level,qualification=None,support=support,program=program,header=header,
                      normal=answer,roleNames=names,exports=raw,witnessFuel=fuel,residuals=0),"invoke claims "+name)
        if i%2:
            same(key(raw),key(rows[i-1]["exports"]),"shared invocation expansion")
            results.append(dict(case=name,matrixInput=s["input"],profileInput=level,normal=answer))
    return results


def incremental_outcome(counters):
    """Recheck the counter threshold from live measured.counters. Other gates stay separate."""
    same([counters[k] for k in ("schema","scope","acceptance","outcome3")],
         ["theseus.b1-edit-counters/2","edited-module-commands",False,None],"counter scope")
    arms={"edit":("clean","warm-lake","warm-reuse"),"reuse":("declaration-only","subproof")}
    modules={"edit-a":"MeasuredCount","edit-b":"MeasuredReset"}
    metrics=("steps","totals.elaboration")
    cases=[(r,c,p,a,v[-1]) for r,v in arms.items() for c in modules
           for p in ("fresh","repeat") for a in v[:-1]]
    rows=counters["observations"]
    need(len(rows)==100 and len({sha(o["status"]) for o in rows})==100,"counter observations")
    entries={o["role"]["key"]:o for o in rows}
    need(len(entries)==100,"duplicate counter slot")

    def measurement(row,case,output,arm,trial):
        order=arms[row] if trial%2 else arms[row][::-1]
        k="slot/"+key(dict(row=row,case=case,output=output,arm=arm,trial=trial,order=order.index(arm),
                           protocol="paired",history=None,edit=None,size=None))
        need(k in entries,"missing counter slot")
        obs=entries[k]
        same([obs["role"][f] for f in ("row","case","output","arm","trial","module")],
             [row,case,output,arm,trial,modules[case]],"counter role")
        same(obs["usage"]["outcome"],"passed","counter attempt")
        steps=integer(obs["steps"])
        same(steps,len(obs["attempts"]),"counter trace")
        costs=obs["totals"]
        elab=integer(costs["elaboration"])
        same(integer(costs["raw"],1),integer(costs["checking"])+integer(costs["search"])+elab,
             "whole-module partition")
        return k,(steps,elab),obs["attempts"]

    comparisons,failed=[],[]
    for g,ident in zip(counters["comparisons"],cases,strict=True):
        row,case,output,control,target=ident
        same([g[f] for f in ("row","case","output","control","target")],ident,"counter comparison")
        deltas=[]
        for trial,pair in enumerate(g["pairs"],1):
            need(trial<=5,"extra counter pair")
            a,u,attempts=measurement(row,case,output,control,trial)
            b,v,remaining=measurement(row,case,output,target,trial)
            same([pair["trial"],pair["control"],pair["target"]],[trial,a,b],"counter pair")
            if row=="reuse":
                need(attempts and remaining==[],"no omitted search")
                same(g["omittedFromParentTrace"],attempts,"declaration control")
            diff=[x-y for x,y in zip(u,v,strict=True)]
            same([pair["difference"][m] for m in metrics],diff,"paired difference")
            deltas.append(diff)
        need(len(deltas)==5,"missing counter pair")
        median={m:sorted(d[i] for d in deltas)[2] for i,m in enumerate(metrics)}
        same({m:g["median"][m] for m in metrics},median,"paired median")
        if row=="edit":
            unmet=[m for m in metrics if median[m]<=0]
            same(g["strictlyPositive"],not unmet,"counter threshold")
            comparisons.append(dict(case=case,output=output,control=control,median=median,met=not unmet))
            if unmet:
                failed.append(dict(case=case,output=output,control=control,metrics=unmet))
    same(counters["editMediansPositive"],not failed,"counter verdict")
    return dict(met=not failed,comparisons=comparisons,failed=failed,counters=key(counters))


def summarize(ctx, projected, records, joins):
    """Count base reservations once. The approved decision owns any extra paired trials."""
    policy=c.policies()[1]
    base={"slot/"+s["slot"]:s for s in c.slots(policy,[])}
    groups=dict(policy["outcomes"])
    groups.update({"theorem/"+r:[r] for r in policy["mandatoryTheorems"]})
    groups["shared"]=policy["sharedTrial"]
    evidence={}
    inspections=ctx.inspections or {}
    need(set(inspections)<= {"4","7"},"unknown inspection")

    def reader(k):
        row=projected[k]
        result=records[row["owner"]].checked.result
        same(key(result),row["result"],"outcome reader")
        return result

    def summary(tag,rows):
        expected={k:s for k,s in base.items() if s["row"] in rows}
        need(expected,"missing outcome row")
        if tag=="6":
            auto,=expected
            expected.update({"confirm/"+auto:base[auto],"public-score":None})
        if tag=="1":
            expected["a5-check"]=None
        if tag=="7":
            expected.update({"fresh-aggregate":None,"root-replays":None})
        if tag=="integrated":
            expected.update({k:s for k,s in base.items() if s["row"]=="packages"})
        missing,failed,unused=[],[],[]
        for k,s in expected.items():
            if k not in projected:
                missing.append(k)
                continue
            r=projected[k]
            if s:
                same(ctx.slots[k.removeprefix("confirm/")],s,"base slot")
                same(r["policy"],key(s),"base policy")
            if r["status"]=="not-started" and tag=="1" and s and s["arm"] in ("two","four","six"):
                unused.append(k)
            elif r["status"]!="checked":
                failed.append(k)
            elif s:
                for role in ("controls","replay"):
                    same([n for n,_ in r[role]],s[role],"outcome "+role)
        data={k:key(projected[k]) for k in expected if k in projected}
        facts={}
        inspection=None
        if tag=="3":
            same(joins["review"],key(ctx.edits),"edit review")
            facts=incremental_outcome(ctx.edits["series"]["measured"]["counters"])
            same(joins["positiveMedians"],facts["met"],"checkpoint medians")
            if not facts["met"]:
                failed.append("paired-medians")
        if not missing and not failed:
            def source(row):
                keys=[k for k,s in expected.items() if s and s["row"]==row and not k.startswith("confirm/")]
                first=reader(keys[0])
                same([projected[k]["result"] for k in keys],[key(first)]*len(keys),"grouped "+row)
                return first
            if tag=="1":
                pilot=source("overlap")
                facts=overlap(pilot["witness"])
                facts["arm"]=pilot["witnessArm"]
            elif tag=="2":
                for row in ("composition","substitution"):
                    facts[row]=composition(row,[s for s in expected.values() if s["row"]==row],source(row))
            elif tag=="4":
                facts["profiles"]=invocation_outcome(source("invoke")["rows"])
                inspection=inspect_scope(ctx.src["commit"],ctx.approved["review"],tag,data,
                    [r["case"] for r in facts["profiles"]],inspections.get(tag))
            elif tag=="5":
                facts=specifications(expected,projected,source("specification"))
            elif tag=="6":
                score=reader("public-score")
                confirm=reader("confirm/"+auto)
                same([score["schema"],score["status"],score["observation"],score["event"]["kind"]],
                     ["theseus.b1-score/1","public-prerequisite",projected["public-score"]["receipt"],
                      "public-score"],"public score")
                same(confirm["original"],sha(score["event"]["evidence"]),"original public proof")
                original=score["event"]["data"]["stack"]
                need(original in ("recorded","miss"),"public disposition")
                same(ctx.decision["transfer"]["publicMet"],original=="recorded","public first result")
                facts=dict(first=original,coverage=ctx.decision["publicMet"],unresolved=confirm["unresolved"])
                if original!="recorded" or facts["coverage"] is not True or facts["unresolved"]:
                    failed.append("public-first")
            elif tag=="7":
                facts=installations(expected,projected,reader)
                inspection=inspect_scope(ctx.src["commit"],ctx.approved["review"],tag,data,
                    ["isolated","aggregate","individual"],inspections.get(tag))
            elif tag=="integrated":
                facts=workflow(expected,projected,source("workflow"))
        need(inspection is not None or tag not in inspections,"unused inspection")
        if inspection:
            missing.extend(inspection["missing"])
            failed.extend(inspection["failed"])
        status="failed" if failed else "incomplete" if missing else "met"
        return dict(rows=rows,status=status,evidence=data,missing=missing,failed=failed,
                    notStarted=unused,details=facts,inspection=inspection)

    for tag,rows in groups.items():
        evidence[tag]=summary(tag,rows)
    return evidence
