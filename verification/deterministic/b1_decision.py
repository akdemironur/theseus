"""Decide only from checked pre-delivery evidence. No launch, transfer credit or final verdict."""
from dataclasses import dataclass
import json
from pathlib import Path
from statistics import median
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_assist as a
import b1_impact as impact
import b1_maint as maintenance
import b1_panel as panel
from b1_first import ROOT, c, draw, s, wire, key, need, same, sha, integer
from b1_assist import f

SELF=c.BASE+"b1_decision.py"
RECOUNT=c.BASE+"panel/impact.py"
SCHEMA="theseus.b1-decision/1"
ARMS=["fallback","candidate"]
CONTROLS=["report:"+k for k in ("case-logic","unpaired-promotion","lost-control","budget-increase")]


def scope(src,slots,matrix):
    row,=[r for r in matrix["rows"] if r["id"]=="decision"]
    same([row["arms"],row["controls"],row["applications"],row["protocol"]],
         [ARMS,CONTROLS,["fixed"],"ordered"],"decision row")
    found={k:v for k,v in slots.items() if v["row"]=="decision"}
    wanted={"slot/"+v["slot"]:v for v in c.slots(dict(matrix,rows=[row]),[])}
    same(list(found.items()),list(wanted.items()),"decision slots")
    result=[]
    for k,v in found.items():
        same([v["lane"],v["condition"]],["serial",None],"decision lane")
        owner=dict(revision=src["commit"],lane=v["lane"],policy=key(v))
        result.append(dict(keys=[k],revision=owner["revision"],lane="serial",condition=None,policy=key([owner]),
                           output="decision-"+v["arm"],argv=[sys.executable,"-IB",SELF,"attest",v["arm"]],
                           env=dict(PATH="/usr/bin:/bin",LC_ALL="C.UTF-8",TZ="UTC")))
    return result


def jobs(root,src,reserved,slots):
    draw.gate.direct(root)
    for module,path in [(sys.modules[__name__],SELF),(a,a.SELF),(panel,panel.SELF),(maintenance,maintenance.SELF),
                        (impact,impact.SELF),(f,f.SELF)]:
        need(Path(module.__file__).resolve()==ROOT/path,"installation")
        same(draw.gate.raw(ROOT/path),src["files"][path]["sha256"],path)
    same(draw.gate.raw(ROOT/RECOUNT),src["files"][RECOUNT]["sha256"],RECOUNT)
    result=scope(src,slots,c.policies()[1])
    for j in result:
        same({k:j[k] for k in "keys revision lane condition policy".split()},reserved[j["keys"][0]],"reservation")
    return result


def transfer(snapshot):
    """Use the original public proof, then distinguish open work, links and assisted work."""
    first=snapshot["release"]
    jobs=snapshot["jobs"]
    same(list(jobs),a.ORDER[:4],"assisted identities")
    original={n:[e for e in first["attempts"] if e["role"]==n] for n in f.ROLES}
    after={}
    for role in a.REPAIR:
        job=jobs["assist-"+role]
        after[role]=[e for e in job["events"] if not e["again"] and e["kind"]!="negative"]
        same([e["id"] for e in after[role]],[e["id"] for e in original[role]],"assisted denominator")
    def closed(events,prefix="",levels=f.TIER):
        group=[e for e in events if e["id"].startswith(prefix)]
        return bool(group) and all(e["state"]=="proved" and e["classUsed"] in levels for e in group)
    def callers(events,branches):
        return all(closed(events,b+".",f.TIER[:1]) for b in branches)
    providers={}
    for n in s.LIBS:
        fresh=first["denominator"][n] not in first["selfAuthored"]
        events=original[n]
        providers[n]=dict(external=fresh,body=closed(events,"body."),whole=closed(events),
                          openClients=all(closed(events,b+"."+k,f.TIER[:1])
                              for b in ("caller","boundary") for k in ("client","import")),
                          clients=callers(events,("caller","boundary")))
    unseen=[n for n,r in providers.items() if r["external"] and r["body"] and r["clients"]]
    completed=all(not j["receipt"]["unresolved"] for j in jobs.values())
    # A provider miss can block installation. The open client still had to close before diagnosis.
    linked=all(all(e["state"]=="proved" and
                   (e["kind"]!="client" or e["classUsed"]==f.TIER[0]) for e in after[n]) for n in a.REPAIR)
    unchanged=closed(original[s.CLIENT],"combined.client",f.TIER[:1]) and all(
        e["delta"] is None for e in jobs["assist-"+s.CLIENT]["events"])
    public=not snapshot["base"]["failures"]
    loops={n:dict(complete=closed(original[n]),external=first["denominator"][n] not in first["selfAuthored"])
           for n in s.LOOPS}
    met=first["controlsPassed"] and len(unseen)>=2 and all(r["openClients"] for r in providers.values())
    return dict(publicMet=public,transferMet=met and completed and linked and unchanged,unseen=unseen,
                providers=providers,loops=loops,combinedUnchanged=unchanged,completeAfterAssistance=completed,
                firstFailures=[e["record"] for e in first["failures"]],denominator=first["denominator"],
                selfAuthored=first["selfAuthored"])


def veto(case_logic,paired,controls,budget):
    for ok,reason in zip((not case_logic,paired,controls,budget),CONTROLS,strict=True):
        if not ok:
            return reason
    return None


def negatives():
    good=[False,True,True,True]
    same(veto(*good),None,"positive policy")
    out={}
    for i,label in enumerate(CONTROLS):
        bad=good.copy()
        bad[i]=not bad[i]
        same(veto(*bad),label,"policy rejection")
        out[label]=key(bad)
    return out


def series(matrix,slots,requested,studies,earliest,limit):
    """Separate matched observations only. A comparison row alone never changes the default."""
    base={r["id"] for r in matrix["rows"] if r["protocol"]=="compare"}
    due=sorted({r["row"] for r in slots.values() if r["protocol"]=="paired" and r["row"] in base})
    same(requested,due,"reviewed paired rows")
    need("packages" not in requested,"package timing follows delivery")
    same(sorted(studies),requested,"predeclared comparisons")
    wanted={"slot/"+r["slot"]:r for r in c.slots(matrix,requested)
            if r["row"] in studies and r["protocol"]=="paired"}
    same([(k,x) for k,x in slots.items() if x["row"] in studies and x["protocol"]=="paired"],
         list(wanted.items()),"paired coverage")
    seen=set()
    times=[]
    results={}
    for name in requested:
        spec=studies[name]
        c.fields(spec,"plan frozenNs strongest candidate applications alternatives evidence observations")
        rows={k:v for k,v in wanted.items() if v["row"]==name}
        declared,=[r for r in matrix["rows"] if r["id"]==name]
        same(spec["alternatives"],declared["arms"],"all alternatives")
        low,high=spec["strongest"],spec["candidate"]
        need(low!=high and {low,high}<=set(declared["arms"]),"opposing arms")
        sha(spec["evidence"])
        same(spec["plan"],key({k:v for k,v in spec.items() if k not in ("plan","evidence","observations")}),
             "series policy")
        apps=spec["applications"]
        same(sorted(apps),sorted(set(declared["applications"])),"applications")
        frozen=integer(spec["frozenNs"],1)
        need(frozen<=earliest,"late predeclaration")
        observations=spec["observations"]
        same([x["key"] for x in observations],list(rows),"crossover order")
        errors=[]
        sources=set()
        inputs={}
        for app in apps.values():
            c.fields(app,"source independent laws support budget controls caseLogic authors")
            sources.add(sha(app["source"]))
            sha(app["laws"])
            sha(app["support"])
            sha(app["budget"])
            need(type(app["independent"]) is bool and type(app["caseLogic"]) is bool,"scope flags")
            same(sorted(app["authors"]),sorted(declared["arms"]),"author unions")
            for value in app["authors"].values():
                integer(value)
            if not app["independent"]:
                errors.append("dependent application")
        last=frozen
        for e in observations:
            c.fields(e,"key source laws budget controls support host options clock endNs receipt success wallNs noiseNs noise owner")
            r=rows[e["key"]]
            app=apps[r["case"]]
            same([e["source"],e["laws"],app["controls"]],[app["source"],app["laws"],r["controls"]],"application")
            same([sha(e["host"]),sha(e["options"])],[observations[0]["host"],observations[0]["options"]],"environment")
            need(last<=integer(e["clock"],1)<integer(e["endNs"],1)<=limit,"trial time")
            times.append((e["clock"],e["endNs"]))
            last=e["endNs"]
            owner=e["owner"]
            c.fields(owner,"command startNs endNs exit sha256")
            need(integer(owner["startNs"],1)<=e["clock"]<last<=integer(owner["endNs"],1),"owner interval")
            same(owner["exit"],0,"unobserved owner")
            sha(owner["command"])
            sha(owner["sha256"])
            need(integer(e["wallNs"],1)<=last-e["clock"],"wall charge")
            need(type(e["success"]) is bool,"disposition")
            if not e["success"]:
                errors.append("censored")
            if r["arm"]!=low:
                same(e["noise"],None,"misattributed noise")
            for pin in [e["receipt"]]+([e["noise"]] if r["arm"]==low else []):
                need(sha(pin) not in seen,"reused paired observation")
                seen.add(pin)
            if e["support"]!=app["support"]:
                errors.append("changed support")
            reason=veto(app["caseLogic"],True,e["controls"]==r["controls"],e["budget"]==app["budget"])
            if reason:
                errors.append(reason)
            # One independent self-comparison delta per counterpart pair, carried by the simpler arm.
            need((type(e["noiseNs"]) is int if r["arm"]==low else e["noiseNs"] is None),"noise assignment")
            case=(r["case"],r["history"],r["edit"],r["size"],r["output"])
            inputs.setdefault(case,{}).setdefault(r["trial"],{})[r["arm"]]=e
        if len(sources)<2:
            errors.append("one independent application")
        contrasts=[]
        for case,by_trial in inputs.items():
            same(list(by_trial),list(range(1,6)),"five trials")
            pairs=list(by_trial.values())
            if not all(e["success"] for rec in pairs for e in rec.values()):
                contrasts.append(dict(case=list(case),complete=False))
                continue
            noise=median(abs(rec[low]["noiseNs"]) for rec in pairs)
            gain=median(rec[low]["wallNs"]-rec[high]["wallNs"] for rec in pairs)
            authors=apps[case[0]]["authors"]
            saved=authors[low]-authors[high]
            if not (gain>noise or (saved>0 and gain>=-noise)):
                errors.append("no robust gain")
            contrasts.append(dict(case=list(case),complete=True,noise=noise,gain=gain,saved=saved))
        need(contrasts,"empty comparison")
        results[name]=dict(contrasts=contrasts,reasons=sorted(set(errors)),passed=not errors,study=key(spec))
    ordered=sorted(times)
    need(all(end<=start for (_,end),(start,_) in zip(ordered,ordered[1:])),"concurrent timing")
    return results


def pricing(root,src,review,record):
    """Rebuild the term graph, exact unions and changed-file sensitivity before delivery."""
    from importlib.util import spec_from_file_location, module_from_spec
    folder=root/"decision-price"
    source=ROOT/RECOUNT
    same(draw.gate.raw(source),src["files"][RECOUNT]["sha256"],"recount reader")
    spec=spec_from_file_location("decision_recount",source)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    report=a.authenticated(record)
    c.fields(report,"revision tree review query terms exit compiler closure authority "+f.CLOCK+" "+f.METER)
    query=module.analyze().encode()
    same([report[k] for k in ("revision","tree","review","query","exit")],
         [src["commit"],src["tree"],review,c.digest(query),0],"checked query")
    for field in ("compiler","closure","authority"):
        sha(report[field])
    def stable():
        need(folder.is_dir() and folder.resolve()==folder,"price directory")
        for filename,k in [("Query.lean","query"),("terms.jsonl","terms")]:
            same(draw.gate.raw(folder/filename),sha(report[k]),"term inventory")
    stable()
    actual=module.analyze(folder)
    same(actual["graph"]["terms"],report["terms"],"early terms")
    stable()
    return actual,draw.timing(report,(0,0))


def core(cost):
    return {k:v for k,v in cost.items() if k not in ("graph","extra","review")}


@dataclass(frozen=True)
class Inputs:
    """Only the supervisor constructs these arguments, including the authorities for review and trials."""
    session: a.Session
    maintenance: list
    meters: list
    query: a.Evidence
    audit: a.Evidence
    studies: dict


def policy(src,review,slots,matrix,requested,snapshot,pairs,meters,price,audit,studies,after):
    authority=a.authenticated(audit)
    c.fields(authority,"revision tree review release assisted timings costs edits findings checked fallback candidate "
             "inspector freezeNs series startNs endNs utcStartNs utcEndNs userUs systemUs peakKiB")
    first=snapshot["release"]
    same([first["revision"],first["tree"],first["review"]],[src["commit"],src["tree"],sha(review)],"first identity")
    same([authority[k] for k in ("revision","tree","review","release","assisted","timings","costs","edits","series")],
         [src["commit"],src["tree"],review,key(first),snapshot["head"],key(meters),key(price),key(pairs),key(studies)],
         "independent decision inspection")
    sha(authority["inspector"])
    sha(authority["findings"])
    flags=authority["checked"]
    c.fields(flags,"sameJudgments strongestFallback noHiddenShift roles controls budgets replay closures "
             "publicCoverage meaningfulBodies separateCallers frozenPaths analyses")
    need(all(type(x) is bool for x in flags.values()),"inspection flags")
    need(flags["strongestFallback"] and flags["frozenPaths"],"unsupported fallback")
    tail=draw.timing(authority,after)
    need(integer(authority["freezeNs"],1)<first["afterNs"],"late series policy")
    for arm in ARMS:
        sha(authority[arm])
    need(authority["candidate"]!=authority["fallback"],"identical decisions")
    same([meters["schema"],meters["scope"],meters["acceptance"],len(meters["pairs"])],
         [panel.SCHEMA,"known-matched-timing-only",False,20],"timing scope")
    same([price["schema"],price["coverage"],price["revision"],price["promotion"],price["acceptance"]],
         ["theseus.b1-impact/1",dict(tasks=21,panel=16,targets=27),matrix["launch"],False,False],"price scope")
    same([pairs["schema"],[x["label"] for x in pairs["rows"]]],[maintenance.SCHEMA+"/pairs",maintenance.LABELS],
         "maintenance scope")
    readings=series(matrix,slots,requested,studies,integer(authority["freezeNs"],1),authority["startNs"])
    result=transfer(snapshot)
    economic=price["sourceThreshold"] and not meters["failedOwners"] and all(
        flags[k] for k in ("sameJudgments","noHiddenShift","roles","controls","replay","closures"))
    qualified=result["transferMet"] and flags["meaningfulBodies"] and flags["separateCallers"]
    public=result["publicMet"] and flags["publicCoverage"]
    stale=[r["label"] for r in pairs["rows"] if any(t["staleHits"] for arm in r["comparisons"]
                                                      for t in arm["attempts"])]
    eligible=qualified and economic and public and not stale and all(flags.values())
    choice="candidate" if eligible and readings and all(x["passed"] for x in readings.values()) else "fallback"
    return dict(schema=SCHEMA,revision=src["commit"],tree=src["tree"],review=review,release=key(first),
                assisted=snapshot["head"],audit=audit.pin,observations=key(snapshot),impactPin=key(core(price)),
                impactMet=economic,transferMet=qualified,publicMet=public,eligible=eligible,transfer=result,
                controls=negatives(),decisions=readings,choice=choice,selected=authority[choice],acceptance=False,
                pairedStamps={e["key"]:e["owner"] for n in requested for e in studies[n]["observations"]},
                prices=key(price),timings=key(meters),maintenance=key(pairs),stale=stale,
                unmet=[k for k,v in flags.items() if not v],
                beforeNs=tail[0],utcBeforeNs=tail[1])


def prepare(root,src,reserved,slots,review,requested,inputs):
    """Use delivery-independent observations. Recreate these from the raw material on every read."""
    roster=jobs(root,src,reserved,slots)
    need(isinstance(inputs,Inputs) and type(inputs.session) is a.Session,"live decision inputs")
    snapshot=inputs.session.decision()
    original=snapshot["release"]
    meters=panel.check(root,src,slots,panel.jobs(root,src,slots),review,inputs.meters)
    price,tail=pricing(root,src,review,inputs.query)
    pairs=maintenance.paired(maintenance.jobs(root,src,slots),inputs.maintenance)
    first=inputs.maintenance[0].read()
    last=inputs.maintenance[-1].read()
    same([first[k] for k in ("revision","tree","review","prerequisite")],
         [src["commit"],src["tree"],review,key(original)],"maintenance binding")
    after=(max(tail[0],snapshot["afterNs"],last["endNs"],inputs.meters[-1]["endNs"]),
           max(tail[1],snapshot["utcAfterNs"],last["utcEndNs"]))
    decision=policy(src,review,slots,c.policies()[1],requested,snapshot,pairs,meters,price,
                    inputs.audit,inputs.studies,after)
    return roster,decision


def attest(arm,obj):
    c.fields(obj,"schema arm decision previous")
    same([obj["schema"],obj["arm"]],[SCHEMA,arm],"arm")
    sha(obj["decision"])
    if arm=="fallback":
        same(obj["previous"],None,"first arm")
    else:
        same(arm,"candidate","second arm")
        sha(obj["previous"])
    return dict(arm=arm,closed=key(obj))


def packet(decision,arm,previous):
    return dict(schema=SCHEMA,arm=arm,decision=key(decision),previous=previous)


def close(roster,decision,anchors):
    previous=None
    tail=(decision["beforeNs"],decision["utcBeforeNs"])
    owners=[]
    for arm,command,event in zip(ARMS,roster,anchors,strict=True):
        obj=packet(decision,arm,previous)
        c.fields(event,f.CLOCK+" "+f.METER+" command stdin stdout stderr exit")
        same([event[k] for k in ("command","stdin","stdout","stderr","exit")],
             [key(command),c.digest(wire(obj)),c.digest(wire(attest(arm,obj))),c.digest(b""),0],"ordered decision")
        tail=draw.timing(event,tail)
        receipt=dict(arm=arm,packet=obj,anchor=event,**{k:event[k] for k in ("command","startNs","endNs","exit")})
        owners.append(f.stamp(receipt))
        previous=owners[-1]["sha256"]
    return dict(decision,owners=owners,afterNs=tail[0],utcAfterNs=tail[1],status="checked-decision")


def check(root,src,reserved,slots,review,requested,inputs,anchors,stamps):
    roster,decision=prepare(root,src,reserved,slots,review,requested,inputs)
    checked=close(roster,decision,anchors)
    same(checked["owners"],stamps,"supervisor stamps")
    return checked


if __name__=="__main__":
    need(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd()==ROOT and Path(__file__).resolve()==ROOT/SELF
         and len(sys.argv)==3 and sys.argv[1]=="attest" and sys.argv[2] in ARMS,"installed anchor only")
    raw=sys.stdin.buffer.read(4097)
    need(0<len(raw)<=4096,"anchor size")
    obj=json.loads(raw.decode("ascii"))
    same(raw==wire(obj),True,"canonical projection")
    sys.stdout.buffer.write(wire(attest(sys.argv[2],obj)))
