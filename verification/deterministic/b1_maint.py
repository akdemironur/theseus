"""Maintenance after the joint release. In-memory role protocol, no worker or data discovery."""
from dataclasses import dataclass
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_coverage as c
import b1_edit as cost
from b1_coverage import key, fields, need
from b1_barrier import integer, same, sha

ROOT = Path.cwd()
SELF = c.BASE+"b1_maint.py"
SCHEMA = "theseus.b1-maintenance/1"
ROW = "maintenance"
LAUNCH = "3ad4f147fc360b54f6ecb357b85a3d14c4752df7"
ARMS = ("B0","B1")
ROLES = ("operation","client","link","adequacy","witness")
CONTROL = ("revalidation:stale-proof","freshness:changed-include","proof:broken-public-promise")
CHANGES = {
    "change-layout": ["rename","guard-structure","private-layout"],
    "change-owner": ["temporary","changed-destructor"],
    "change-failure": ["failure-point","contract-change"],
}
LABELS = [a+"/"+e for a,changes in CHANGES.items() for e in changes]
CLOCK = "startNs endNs utcStartNs utcEndNs userUs systemUs peakKiB"
ACTIONS = ("origin","unchanged","invalidate","rebuild","relink","clean","fresh",*CONTROL)


def descriptor(src,slot):
    revision=LAUNCH if slot["arm"]=="B0" else src["commit"]
    owner=dict(lane="serial",revision=revision,policy=key(slot))
    return dict(keys=["slot/"+slot["slot"]],lane="serial",revision=revision,condition=None,
                policy=key([owner]),output="maint-"+slot["slot"],
                argv=[sys.executable,"-IB",SELF,"attest",slot["slot"]],
                env=dict(PATH="/usr/bin:/bin",LC_ALL="C.UTF-8",TZ="UTC"))


def scope(src,matrix,slots):
    same(matrix["launch"],LAUNCH,"comparison revision")
    rule, = [r for r in matrix["rows"] if r["id"]==ROW]
    same([rule[k] for k in ("phase","applications","edits","arms","protocol","input","controls","replay","charge")],
         [12,list(CHANGES),CHANGES,ARMS,"compare","interactive",CONTROL,ROLES,
          ["same-edits","manual-equivalents","repairs"]],"released policy")
    chosen={k:s for k,s in slots.items() if s["row"]==ROW and s["protocol"]=="compare"}
    targets=[]
    for label in LABELS:
        case,edit=label.split("/")
        for order,arm in enumerate(ARMS):
            spec=dict(row=ROW,case=case,edit=edit,history=None,size=None,trial=1,protocol="compare",
                      arm=arm,order=order,output="first")
            name="slot/"+key(spec)
            slot=chosen[name]
            same(slot,dict(**spec,slot=key(spec),controls=CONTROL,replay=ROLES,lane="serial",
                           policy=key(rule),cohort="transfer-edits",condition=None,input="interactive"),"maintenance slot")
            targets.append(descriptor(src,slot))
    same(list(chosen),[j["keys"][0] for j in targets],"all seven pairs")
    return targets


def jobs(root,src,slots):
    import b1_first, b1_draw, b1_barrier
    b1_draw.gate.direct(root)
    for name,module in zip(("maint","first","draw","coverage","barrier","edit"),
                           (sys.modules[__name__],b1_first,b1_draw,c,b1_barrier,cost),strict=True):
        path=c.BASE+"b1_"+name+".py"
        need(Path(module.__file__).resolve()==ROOT/path,"shadowed "+name)
        same(b1_draw.gate.raw(ROOT/path),src["files"][path]["sha256"],"source "+path)
    return scope(src,c.policies()[1],slots)


def require_first(binding,header):
    from b1_first import require_seal
    require_seal(binding,header)


@dataclass(frozen=True)
class Approved:
    """Independent signature verification is a prerequisite, never a field supplied by a worker."""
    data: dict
    pin: str

    def read(self):
        same(key(self.data),sha(self.pin),"reviewed bytes")
        return self.data


def moment(obj,k="startNs",utc="utcStartNs"):
    return integer(obj[k],1),integer(obj[utc],1)


def precedes(a,b):
    need(a[0]<=b[0] and a[1]<=b[1],"chronology")


def timing(event,tail):
    start,end=moment(event),moment(event,"endNs","utcEndNs")
    precedes(tail,start)
    need(end[0]>start[0] and end[1]>start[1],"empty charge")
    integer(event["userUs"])
    integer(event["systemUs"])
    integer(event["peakKiB"],1)
    return end


def graph(first,plan,case):
    role=case.replace("change-","new-")
    included={role} if role=="new-failure" else {"new-layout","new-owner","new-client"}
    original={}
    for event in first["attempts"]:
        branch,label=event["role"],event["id"]
        if branch not in included:
            continue
        name=branch+"/"+label
        spec=plan["roles"][branch]["proofs"][label]
        uses=[k.removeprefix("external/")+"/body.export" if k.startswith("external/") else branch+"/"+k
              for k,_ in event["uses"]]
        need(name not in original and set(uses)<=original.keys(),"missing or cyclic first dependency")
        original[name]=dict(kind=event["kind"],needs=uses,first=sha(event["record"]),
                            claim=sha(spec["claim"]),script=sha(spec["script"]),budget=sha(spec["budget"]))
    need(set(ROLES)<={r["kind"] for r in original.values()} and role+"/body.import" in original,"first roots")
    for suffix in ("caller","boundary"):
        need(role+"/"+suffix+".client" in original,"missing caller")
    if len(included)>1:
        need("new-client/combined.link" in original,"missing combined client")
    return role,original


def charge(obj):
    fields(obj,"receipt lines tokens wallNs")
    sha(obj["receipt"])
    for f in ("lines","tokens","wallNs"):
        integer(obj[f],1)
    return obj


def review_edit(first,plan,label,edit):
    case,kind=label.split("/")
    role,roots=graph(first,plan,case)
    fields(edit,"id source original edited reads claims oldView newView oldEffect newEffect user controls arms")
    same(edit["id"],first["denominator"][role],"unchanged selected identity")
    old,new=edit["original"],edit["edited"]
    same(sorted(old),sorted(new),"same include tree")
    for file in old:
        path=Path(file)
        need(not path.is_absolute() and ".." not in path.parts and path.as_posix()==file,"source path")
        sha(old[file])
        sha(new[file])
    changed=sorted(f for f in old if old[f]!=new[f])
    need(changed and all(Path(f).suffix in (".cpp",".hpp",".h",".cc") for f in changed),"physical mutation")
    same(edit["oldView"],plan["roles"][role]["roles"]["interface"],"original public view")
    contract=kind=="contract-change"
    effect=kind in ("changed-destructor","failure-point")
    need((sha(edit["oldView"])!=sha(edit["newView"]))==contract,"public change")
    need((sha(edit["oldEffect"])!=sha(edit["newEffect"]))==effect or contract,"observable change classification")
    claims=edit["claims"]
    same(sorted(claims),sorted(roots),"whole claim domain")
    delta=[k for k,v in roots.items() if sha(claims[k])!=v["claim"]]
    need(all(k.startswith(role+"/") for k in delta),"peer claim drift")
    if contract:
        need(any(roots[k]["kind"]=="operation" for k in delta),"contract edit missing revised operation")
    else:
        preserved={"client","provider","export"}
        if not effect:
            preserved.update(("link","adequacy","witness"))
        need(not any(roots[k]["kind"] in preserved for k in delta),"stable caller or interface changed")
    imports=[k for k,v in roots.items() if v["kind"]=="import"]
    reads=edit["reads"]
    same(sorted(reads),sorted(imports),"untracked import")
    dirty=set(delta)
    for name,paths in reads.items():
        r,node_id=name.split("/",1)
        sources=[h for t,h in plan["roles"][r]["dependencies"][node_id] if t=="source"]
        same(paths,sorted(set(paths)),"import path inventory")
        need(paths and set(paths)<=old.keys() and len(sources)==1,"source closure")
        if name==role+"/body.import":
            same(sha(edit["source"]),sources[0],"selected source identity")
        if set(paths).intersection(changed):
            dirty.add(name)
    need(set(changed)<=set(reads[role+"/body.import"]),"wrong changed source")
    for k,node in roots.items():
        if dirty.intersection(node["needs"]):
            dirty.add(k)
    old_clients=[k for k,v in roots.items() if v["kind"]=="client" and k not in delta]
    relink=[k for k,v in roots.items() if v["kind"]=="link" and k in dirty]
    need(relink and (old_clients or contract),"no changed implementation reaches a client")
    charge(edit["user"])
    same(sorted(edit["controls"]),sorted(CONTROL),"assigned controls")
    need(len({sha(x) for x in edit["controls"].values()})==3,"control alias")
    same(sorted(edit["arms"]),list(ARMS),"arm profiles")
    for spec in edit["arms"].values():
        fields(spec,"revision implementation commands reader support scripts gap manual")
        for f in ("implementation","reader","support"):
            sha(spec[f])
        same(sorted(spec["scripts"]),sorted(roots),"script inventory")
        for name,script in spec["scripts"].items():
            sha(script)
            if roots[name]["kind"]=="client":
                same(script,roots[name]["script"],"caller script")
        same(sorted(spec["commands"]),sorted(ACTIONS),"harness stages")
        need(len({sha(k) for k in spec["commands"].values()})==len(ACTIONS),"recipe alias")
        if spec["gap"] is None:
            same(spec["manual"],None,"unreported fallback")
        else:
            sha(spec["gap"])
            charge(spec["manual"])
    need(edit["arms"]["B0"]["implementation"]!=edit["arms"]["B1"]["implementation"],"same implementation")
    common={k:v for k,v in edit.items() if k!="arms"}
    return dict(label=label,role=role,roots=roots,scope=key(common),claims=claims,changedClaims=delta,
                affected=sorted(dirty),changedFiles=changed,clients=old_clients,relink=relink,
                classification="contract" if contract else "effect" if effect else "stable")


def verify_files(edit,original,edited):
    """Custodian checks actual bytes privately for each task, including every unchanged include."""
    for label,files in (("original",original),("edited",edited)):
        need(all(isinstance(v,bytes) for v in files.values()),"input bytes")
        same({k:c.digest(v) for k,v in files.items()},edit[label],"material "+label)


def prepare(src,job,slot,first,first_plan,approval,header,materials):
    require_first(first,header)
    same(job,descriptor(src,slot),"reservation")
    label=slot["case"]+"/"+slot["edit"]
    need(label in LABELS and slot["row"]==ROW and slot["arm"] in ARMS and slot["protocol"]=="compare","task")
    identity=dict(row=ROW,case=slot["case"],edit=slot["edit"],history=None,size=None,trial=1,
                  protocol="compare",arm=slot["arm"],order=ARMS.index(slot["arm"]),output="first")
    same([{k:slot[k] for k in identity},slot["slot"],slot["lane"],slot["condition"]],
         [identity,key(identity),"serial",None],"slot scope")
    same([first["revision"],first["tree"],first["acceptance"],first["transferCredit"],first["blindCredit"]],
         [src["commit"],src["tree"],False,0,0],"scope")
    same(key(first_plan),first["plan"],"sealed first-plan manifest")
    need(isinstance(approval,Approved),"missing independent edit review")
    doc=approval.read()
    fields(doc,"schema review prerequisite atNs utcAtNs authority edits")
    same([doc["schema"],doc["review"],doc["prerequisite"]],[SCHEMA+"/review",first["review"],key(first)],"review")
    sha(doc["authority"])
    approved=moment(doc,"atNs","utcAtNs")
    precedes(moment(first,"afterNs","utcAfterNs"),approved)
    precedes(approved,moment(header))
    same(header,dict(review=first["review"],prerequisite=key(first),approval=approval.pin,command=key(job),
                     startNs=header["startNs"],utcStartNs=header["utcStartNs"]),"work opening")
    same(sorted(doc["edits"]),sorted(LABELS),"maintenance denominator")
    checked={name:review_edit(first,first_plan,name,data) for name,data in doc["edits"].items()}
    for case,kinds in CHANGES.items():
        group=[doc["edits"][case+"/"+k] for k in kinds]
        need(len({key([e[f] for f in ("original","oldView","oldEffect")]) for e in group})==1 and
             len({key(e["edited"]) for e in group})==len(group),"crossed edits")
    for arm in ARMS:
        need(len({e["arms"][arm]["implementation"] for e in doc["edits"].values()})==1,"engine revision drift")
        for e in doc["edits"].values():
            same(e["arms"][arm]["revision"],LAUNCH if arm=="B0" else src["commit"],"implementation revision")
    edit=doc["edits"][label]
    fields(materials,"original edited")
    verify_files(edit,**materials)
    return dict(**checked[label],slot=slot["slot"],header=header,revision=src["commit"],tree=src["tree"],arm=slot["arm"],
                profile=edit["arms"][slot["arm"]],common={k:v for k,v in edit.items() if k!="arms"})


def recipe(ctx,epoch,scripts):
    """Interactive iterator. Send only the checked object pin or None after each request."""
    roots=ctx["roots"]
    original=ctx["profile"]["scripts"]
    dirty=set(ctx["affected"])|{k for k in roots if original[k]!=scripts[k]}
    for k in roots:
        if dirty.intersection(roots[k]["needs"]):
            dirty.add(k)
    def request(stage,name,deps,old=None):
        negative=stage in CONTROL
        spec=None if negative else roots[name]
        target=ctx["common"]["controls"][stage] if negative else (
            spec["claim"] if stage=="origin" else ctx["claims"][name])
        return dict(owner=key(ctx["header"]),scope=ctx["scope"],arm=ctx["arm"],epoch=epoch,
                    revision=ctx["profile"]["revision"],implementation=ctx["profile"]["implementation"],
                    action=stage,command=ctx["profile"]["commands"][stage],target=name,claim=target,
                    inputs=key(ctx["common"]["original" if stage=="origin" else "edited"]),
                    script=None if negative else (original if stage=="origin" else scripts)[name],budget=None if negative else spec["budget"],
                    uses=deps,candidate=old,blocked=[n for n,h in deps if h is None],recipe=key(ctx["profile"]))
    for control in CONTROL:
        yield request(control,control,[])
    def uses(name,table):
        return [[k,table[k]] for k in roots[name]["needs"]]
    origin,warm,clean={},{},{}
    for name in roots:
        origin[name]=yield request("origin",name,uses(name,origin))
    for name in roots:
        inputs=uses(name,warm)
        candidate=origin[name]
        if candidate is not None:
            if name in dirty:
                yield request("invalidate",name,[],candidate)
            else:
                hit=yield request("unchanged",name,inputs,candidate)
                if hit:
                    warm[name]=hit
                    continue
        kind="relink" if name in dirty and roots[name]["kind"]=="link" else "rebuild"
        warm[name]=yield request(kind,name,inputs)
    for name in roots:
        clean[name]=yield request("clean",name,uses(name,clean))
    for name in roots:
        yield request("fresh",name,[["edited",warm[name]],["independent",clean[name]]])


def event(request,item,tail,seen,reader):
    need(isinstance(item,Approved),"missing independent validation")
    e=item.read()
    fields(e,"reader request state reason evidence artifact audit diagnostics execution established")
    same([e["request"],e["reader"]],[key(request),reader],"authenticated role validation")
    for pin in (item.pin,sha(e["diagnostics"]),sha(e["evidence"])):
        need(pin not in seen,"reused event")
        seen.add(pin)
    stage,state,step=request["action"],e["state"],e["execution"]
    same(e["established"],request["claim"] if state=="proved" else None,"observed conclusion")
    expected="rejected" if stage in CONTROL else "invalidated" if stage=="invalidate" else "proved"
    if request["blocked"]:
        same([state,e["reason"],step,e["artifact"],e["audit"]],
             ["blocked",request["blocked"],None,None,None],"missing prerequisites")
        return tail
    fields(step,CLOCK+" revision implementation command inputs uses exit hb unavailable bytes logs")
    same([step["revision"],step["implementation"]],[request["revision"],request["implementation"]],"runtime")
    same([step["command"],step["inputs"],step["uses"]],
         [request["command"],request["inputs"],key(request["uses"])],"actual execution")
    end=timing(step,tail)
    sha(step["logs"])
    integer(step["bytes"])
    if step["hb"] is None:
        sha(step["unavailable"])
    else:
        cost.costs(step["hb"])
        same(step["unavailable"],None,"accounted partition")
    need(type(step["exit"]) is int,"exit status")
    if state=="miss":
        need(e["reason"] in ("import","proof","link","replay","budget","audit","cache-miss","stale-hit"),
             "unclassified failure")
        need(e["reason"]!="stale-hit" or stage=="invalidate" or stage in CONTROL,"stale probe")
        same([e["artifact"],e["audit"]],[None,None],"failure released proof")
        return end
    same(state,expected,"unearned execution")
    sha(e["audit"])
    if state=="proved":
        same([step["exit"],e["reason"]],[0,None],"positive outcome")
        sha(e["artifact"])
        if stage=="unchanged":
            same(e["artifact"],request["candidate"],"changed reuse candidate")
    else:
        need(step["exit"] in (0,1),"ordinary rejection")
        same([e["reason"],e["artifact"]],[stage,None],"wrong rejection stage")
    return end


def subtotal(events):
    steps=[r["execution"] for r in events if r["execution"] is not None]
    return dict(commands=len(steps),wallNs=sum(e["endNs"]-e["startNs"] for e in steps),
                peakKiB=max((e["peakKiB"] for e in steps),default=0),
                userUs=sum(e["userUs"] for e in steps),systemUs=sum(e["systemUs"] for e in steps),
                bytes=sum(e["bytes"] for e in steps),missingCounters=sum(e["hb"] is None for e in steps),
                counters={k:sum(e["hb"][k] for e in steps if e["hb"] is not None) for k in cost.COSTS})


def pass_report(ctx,index,scripts,records,tail,seen):
    session=recipe(ctx,index,scripts)
    request=next(session)
    history=[]
    for item in records:
        need(request is not None,"extra attempt")
        tail=event(request,item,tail,seen,ctx["profile"]["reader"])
        history.append(dict(stage=request["action"],target=request["target"],pin=item.pin,**item.data))
        try:
            request=session.send(item.data["artifact"])
        except StopIteration:
            request=None
    need(request is None,"incomplete proof pass")
    def names(action,status):
        return [e["target"] for e in history if e["stage"]==action and e["state"]==status]
    failures=[e["pin"] for e in history if e["state"] in ("miss","blocked")]
    result=dict(index=index,scripts=key(scripts),events=history,failures=failures,
                invalidated=names("invalidate","invalidated"),unchanged=names("unchanged","proved"),
                rebuilt=names("rebuild","proved"),relinked=names("relink","proved"),fresh=names("fresh","proved"),
                staleHits=[e["target"] for e in history if e["reason"]=="stale-hit"],
                costs=subtotal(history),byAction={a:subtotal([e for e in history if e["stage"]==a]) for a in ACTIONS},
                complete=not failures)
    return result,tail


def change(plan,prior,ctx,scripts,tail):
    need(isinstance(plan,Approved),"missing intervention review")
    data=plan.read()
    fields(data,"prior scope reader atNs utcAtNs revisions authority")
    same([data["prior"],data["scope"],data["reader"]],
         [key(prior),ctx["scope"],ctx["profile"]["reader"]],"intervention")
    sha(data["authority"])
    time=moment(data,"atNs","utcAtNs")
    precedes(tail,time)
    seen=set()
    for item in data["revisions"]:
        fields(item,"target before after cost")
        name=item["target"]
        need(name in scripts and name not in seen and item["before"]==scripts[name]!=sha(item["after"]),
             "intervention input")
        need(ctx["roots"][name]["kind"]!="client","caller rewrite")
        charge(item["cost"])
        scripts[name]=item["after"]
        seen.add(name)
    need(len({item["cost"]["receipt"] for item in data["revisions"]})==len(data["revisions"]),
         "reused intervention charge")
    return time


def ledger(ctx,batches,interventions):
    """Zero or more repairs plus the mandatory separately observed post-assistance pass."""
    need(len(interventions)>=1 and len(batches)==len(interventions)+1,"before/after coverage")
    tail,seen,reports=moment(ctx["header"]),set(),[]
    scripts=ctx["profile"]["scripts"].copy()
    for i,batch in enumerate(batches):
        if i:
            action=interventions[i-1]
            tail=change(action,reports[-1],ctx,scripts,tail)
            for revision in action.data["revisions"]:
                pin=revision["cost"]["receipt"]
                need(pin not in seen,"repeated modification")
                seen.add(pin)
        report,tail=pass_report(ctx,i,scripts,batch,tail,seen)
        reports.append(report)
    return dict(before=reports[0],intermediate=reports[1:-1],after=reports[-1],
                interventions=[a.data for a in interventions]),tail


def attest(slot,packet):
    fields(packet,"slot scope arm authority inspection")
    same(packet["slot"],sha(slot),"installed anchor")
    need(packet["arm"] in ARMS,"unknown arm")
    for k in ("scope","authority","inspection"):
        sha(packet[k])
    return dict(slot=slot,closed=key(packet))


def projection(ctx,inspection):
    return dict(slot=ctx["slot"],
                scope=ctx["scope"],arm=ctx["arm"],authority=ctx["header"]["approval"],inspection=key(inspection))


def wire(obj):
    return c.encode(obj)+b"\n"


def close(ctx,analysis,tail,anchor):
    header=ctx["header"]
    packet=projection(ctx,analysis)
    reply=attest(packet["slot"],packet)
    fields(anchor,CLOCK+" command stdin stdout stderr exit")
    same([anchor[k] for k in ("command","stdin","stdout","stderr","exit")],
         [header["command"],c.digest(wire(packet)),c.digest(wire(reply)),c.digest(b""),0],"anchor execution")
    end,utc=timing(anchor,tail)
    spec=ctx["profile"]
    previous=[analysis["before"],*analysis["intermediate"]]
    for prev,revision,nxt in zip(previous,analysis["interventions"],[*previous[1:],analysis["after"]],strict=True):
        last=max(e["execution"]["endNs"] for e in prev["events"] if e["execution"])
        first=min(e["execution"]["startNs"] for e in nxt["events"] if e["execution"])
        need(sum(i["cost"]["wallNs"] for i in revision["revisions"])<=first-last,"unmeasured repair interval")
    return dict(schema=SCHEMA,stage=ROW,revision=ctx["revision"],tree=ctx["tree"],command=header["command"],
                review=header["review"],prerequisite=header["prerequisite"],approval=header["approval"],
                startNs=header["startNs"],endNs=end,utcStartNs=header["utcStartNs"],utcEndNs=utc,exit=0,
                label=ctx["label"],arm=ctx["arm"],scope=ctx["scope"],claims=ctx["claims"],recipe=key(spec),
                implementation=spec["implementation"],armRevision=spec["revision"],
                classification=ctx["classification"],changedClaims=ctx["changedClaims"],affected=ctx["affected"],
                changedFiles=ctx["changedFiles"],clients=ctx["clients"],relink=ctx["relink"],user=ctx["common"]["user"],
                gap=spec["gap"],manual=spec["manual"],inspection=analysis,anchor=anchor,
                complete=analysis["after"]["complete"] and not any(p["staleHits"] for p in previous),
                coverage=spec["gap"] is None,
                acceptance=False,blindCredit=0,transferCredit=0)


def stamp(receipt):
    return {**{k:receipt[k] for k in ("startNs","endNs","command","exit")}, "sha256":c.digest(wire(receipt))}


def check(src,job,slot,first,first_plan,approval,header,materials,batches,interventions,anchor,before):
    ctx=prepare(src,job,slot,first,first_plan,approval,header,materials)
    observed,tail=ledger(ctx,batches,interventions)
    receipt=close(ctx,observed,tail,anchor)
    same(stamp(receipt),before,"authenticated owner")
    return Approved(receipt,key(receipt))


def paired(jobs,reviewed):
    """All 14 checked observations, serial in matrix order. Never pool manual and supported outcomes."""
    need(len(jobs)==len(reviewed)==2*len(LABELS),"pair denominator")
    seen,times,table=set(),(0,0),[]
    for i,label in enumerate(LABELS):
        arms=[]
        for j,name in enumerate(ARMS):
            k=2*i+j
            need(isinstance(reviewed[k],Approved),"missing checked observation")
            r=reviewed[k].read()
            same([r["schema"],r["command"],r["label"],r["arm"]],[SCHEMA,key(jobs[k]),label,name],"arm scope")
            same(r["armRevision"],jobs[k]["revision"],"comparison revision")
            precedes(times,moment(r))
            times=moment(r,"endNs","utcEndNs")
            same([r[f] for f in ("approval","prerequisite","review","revision","tree")],
                 [reviewed[0].data[f] for f in ("approval","prerequisite","review","revision","tree")],"joint approval")
            audit=r["inspection"]
            passes=[audit["before"],*audit["intermediate"],audit["after"]]
            for action in audit["interventions"]:
                for revision in action["revisions"]:
                    pin=revision["cost"]["receipt"]
                    need(pin not in seen,"reused modification charge")
                    seen.add(pin)
            for item in passes:
                for step in item["events"]:
                    for pin in (step["pin"],step["evidence"]):
                        need(pin not in seen,"shared work across passes")
                        seen.add(pin)
            arms.append(r)
        a,b=arms
        for field in ("scope","claims","changedClaims","changedFiles","clients","relink","affected","classification","user"):
            same(a[field],b[field],"same-task "+field)
        need(a["recipe"]!=b["recipe"],"undifferentiated engines")
        table.append(dict(label=label,scope=a["scope"],classification=a["classification"],
                          matchedBefore=all(r["coverage"] and r["inspection"]["before"]["complete"] for r in arms),
                          comparisons=[dict(arm=r["arm"],gap=r["gap"],manual=r["manual"],
                          repairs=[a["revisions"] for a in r["inspection"]["interventions"]],
                          attempts=[dict(costs=t["costs"],complete=t["complete"],failures=t["failures"],
                                         staleHits=t["staleHits"])
                          for t in (r["inspection"]["before"],*r["inspection"]["intermediate"],r["inspection"]["after"])])
                          for r in arms],matched=all(r["coverage"] and r["complete"] for r in arms),
                          user=a["user"]))
    return dict(schema=SCHEMA+"/pairs",rows=table,authority=reviewed[0].data["approval"],
                matchedBefore=sum(r["matchedBefore"] for r in table),matched=sum(r["matched"] for r in table),
                acceptance=False,transferCredit=0,blindCredit=0)


def main():
    need(sys.flags.isolated and sys.dont_write_bytecode and Path(__file__).resolve()==ROOT/SELF and
         len(sys.argv)==3 and sys.argv[1]=="attest","installed anchor only")
    raw=sys.stdin.buffer.read(65537)
    need(0<len(raw)<=65536,"packet length")
    packet=json.loads(raw.decode("ascii"))
    same(raw==wire(packet),True,"packet bytes")
    sys.stdout.buffer.write(wire(attest(sys.argv[2],packet)))


if __name__=="__main__":
    main()
