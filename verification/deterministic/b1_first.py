"""Public first-pass dispatch, escrow and joint release. No candidate access or child launcher."""
from dataclasses import dataclass
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_draw as draw
from b1_draw import ROOT, c, s, key, need, wire
from b1_barrier import same, integer, sha

SELF = c.BASE+"b1_first.py"
SEAL = "first-seal"
SCHEMA = "theseus.b1-first/1"
CLOSED = "theseus.b1-first-seal/1"
ROLES = [*s.LIBS,s.CLIENT,*s.LOOPS]
FAMILIES = ("providers","combined-transfer","loop-transfer")
TIER = ("contract-only","specification-only","annotated","domain-assisted")
PUBLIC = {"source","header","view","contracts","preconditions","matching-links"}
SUBJECTS = PUBLIC | {"model","representation","callee"}
CATEGORIES = [PUBLIC,SUBJECTS,SUBJECTS|{"invariant","variant"},
              SUBJECTS|{"invariant","variant","math","law"}]
FACETS = {"construction","mutator","observation","boundary","cleanup"}
CLOCK = "startNs endNs utcStartNs utcEndNs"
METER = "userUs systemUs peakKiB"


def family(role):
    need(role in ROLES, "unknown first role")
    return FAMILIES[0] if role in s.LIBS else FAMILIES[1] if role==s.CLIENT else FAMILIES[2]


def descriptor(spec,role):
    return dict(spec, output=SEAL if role==SEAL else "first-"+role,
                argv=[sys.executable,"-IB",SELF,"attest",role],env=dict(PATH="/usr/bin:/bin",LC_ALL="C.UTF-8",TZ="UTC"))


def scope(src,slots,matrix):
    series = {k:u for k,u in slots.items() if u["row"] in FAMILIES}
    same([u["case"] for u in series.values()],ROLES,"first-pass roster")
    result={}
    for k,u in series.items():
        case=u["case"]
        row=family(case)
        expected=dict(row=row,case=case,history=None,edit=None,size=None,trial=1,order=0,output="first",
                      protocol="first",arm="presealed" if case==s.CLIENT else "first-attempt")
        same({f:u[f] for f in expected},expected,"first slot")
        same([k,u["slot"],u["lane"],u["condition"]],["slot/"+key(expected),key(expected),"sealed",None],"case")
        policy=next(r for r in matrix["rows"] if r["id"]==row)
        same([u["policy"],u["input"],u["controls"],u["replay"],u["cohort"]],
             [key(policy),policy["input"],policy["controls"],policy["replay"],matrix["cases"][case]["cohort"]],
             "assigned role")
        result[case]=(k,key(u),"sealed")
    result[SEAL]=(SEAL,key([SEAL,key(matrix),src["commit"]]),"serial")
    jobs={}
    for case,(k,p,lane) in result.items():
        spec=dict(revision=src["commit"],policy=p,lane=lane)
        jobs[case]=descriptor(dict(keys=[k],revision=src["commit"],lane=lane,condition=None,policy=key([spec])),case)
    return jobs


def jobs(root,src,reserved,slots):
    draw.gate.direct(root)
    for path,module in ((SELF,__file__),(draw.SELF,draw.__file__),(c.BASE+"transfer/selection.py",s.__file__)):
        need(Path(module).resolve()==ROOT/path,"first-pass installation")
        same(draw.gate.raw(ROOT/path),src["files"][path]["sha256"],path)
    _,matrix,_=c.policies()
    roster=scope(src,slots,matrix)
    for job in roster.values():
        k,=job["keys"]
        same({f:job[f] for f in ("keys","revision","lane","condition","policy")},reserved[k],"reservation")
    return list(roster.values())


@dataclass(frozen=True)
class Plan:
    """Trusted reviewer freezes this entire manifest before *any* attempt."""
    manifest: dict
    pin: str


def graph(role, declaration, controls):
    """Each node is an independent attempt or a recorded blocked consequence."""
    s.exact(declaration,"interface methods destructor helpers","interface inventory")
    sha(declaration["interface"])
    methods,helpers=declaration["methods"],declaration["helpers"]
    need(type(methods) is list and type(helpers) is list and type(declaration["destructor"]) is bool,"inventory")
    names,features=set(),set()
    for m in methods:
        c.fields(m,"name facets")
        s.token(m["name"])
        need(m["name"] not in names and type(m["facets"]) is list and m["facets"] and
             m["facets"]==sorted(set(m["facets"])),"method declaration")
        names.add(m["name"])
        features.update(m["facets"])
    if role in s.LIBS:
        need(features==FACETS|({"destructor"} if declaration["destructor"] else set()),"incomplete provider")
    else:
        need(not methods and not declaration["destructor"],"provider API on other role")
    nodes={}
    def add(branch,kind,*needs,name=None):
        label=branch+"."+(kind if name is None else kind+"."+name)
        need(label not in nodes,"aliased target")
        nodes[label]=dict(branch=branch,kind=kind,needs=list(needs))
        return label
    def roots(branch):
        base=add(branch,"import")
        used=[]
        for h in helpers:
            c.fields(h,"branch name")
            s.token(h["name"])
            if h["branch"]==branch:
                used.append(add(branch,"helper",base,*used,name=h["name"]))
        return [base,*used]
    def caller(branch,imports):
        proof=add(branch,"client",*roots(branch))
        facts=[add(branch,"install",imp,name=str(i)) for i,imp in enumerate(imports)]
        link=add(branch,"link",proof,*facts)
        add(branch,"audit",link,add(branch,"adequacy",link),add(branch,"witness",link))
    if role in s.LIBS:
        view=add("body","view",*roots("body"))
        ops=[add("body","operation",view,name=m["name"]) for m in methods]
        provider=add("body","provider",view,*ops)
        seq=add("body","sequence",provider)
        audited=add("body","audit",seq,provider)
        export=add("body","export",audited)
        caller("caller",[export])
        caller("boundary",[export])
    elif role==s.CLIENT:
        caller("combined",["external/"+n for n in s.LIBS[:2]])
    else:
        law=add("loop","law")
        inv=add("loop","invariant",*roots("loop"),law)
        rank=add("loop","rank",inv,law)
        op=add("loop","operation",inv,rank,law)
        link=add("loop","link",op)
        add("loop","audit",link,add("loop","witness",link))
    need(sum(node["kind"]=="helper" for node in nodes.values())==len(helpers),"unbound helper")
    for control in controls:
        add("control","negative",name=control)
    return nodes


def classify(visible):
    """All available data contributes to the class. No manual steps are eligible in this route."""
    need(type(visible) is list and visible,"empty visibility manifest")
    tags=set()
    for pair in visible:
        need(type(pair) is list and len(pair)==2,"explicit visibility tag and pin")
        tag,pin=pair
        sha(pin)
        tags.add(tag)
    need(len({key(row) for row in visible})==len(visible),"duplicate dependency")
    for i,group in enumerate(CATEGORIES):
        if tags<=group:
            return TIER[i]
    raise ValueError("forbidden proof, repair, tactic, expected answer or environment")


def role_tasks(role,slot,selection,approved,package):
    d=approved[role]
    draw.verify_role(selection,role,d["candidate"],d["inputs"])
    picked=selection["slots"][role]
    same([slot["case"],slot["input"]],[role,picked["firstClass"]],"first class")
    c.fields(package,"roles proofs dependencies")
    for field in package:
        same(key(package[field]),picked["frozen"][field],"precommitted "+field)
    nodes=graph(role,package["roles"],slot["controls"])
    for field in ("proofs","dependencies"):
        same(sorted(nodes),sorted(package[field]),"whole inventory "+field)
    need(set(slot["replay"])<={n["kind"] for n in nodes.values()},"unrepresented replay")
    result={}
    for label,node in nodes.items():
        spec=package["proofs"][label]
        c.fields(spec,"claim script recipe reader rules budget unavailable")
        for f in ("claim","script","recipe","reader","rules","budget"):
            sha(spec[f])
        branch,kind=node["branch"],node["kind"]
        visible=package["dependencies"][label]
        cls=classify(visible)
        if branch!="control":
            forbidden={pin for v in selection["slots"].values() for pin in
                       (v["oracle"],v["frozen"]["expected"],v["frozen"]["proofs"])}
            need(all(pin not in forbidden for _,pin in visible),"oracle or answer leakage")
        if branch in ("caller","boundary","combined"):
            same(cls,TIER[0],"client environment")
            providers={selection["slots"][n]["source"] for n in s.LIBS}
            need(all(pin not in providers for _,pin in visible),"private provider bytes in public scope")
        if branch=="loop":
            need(TIER.index(cls)<=TIER.index(slot["input"]),"excess loop assistance")
        # Supply independent, frozen explanations for any weaker body classes unavailable.
        gap=TIER[1:TIER.index(cls)] if branch in ("body","loop") else []
        s.hashes(spec["unavailable"],gap)
        if branch=="combined" and kind=="client":
            same([spec["script"],picked["extra"]["script"]],[s.SCRIPT,s.SCRIPT],"unchanged composition")
            for provider in s.LIBS[:2]:
                contract=approved[provider]["candidate"]["contract"]
                same(picked["extra"]["contracts"][provider],contract,"composition contract")
                need(["contracts",contract] in visible,"missing composition contract")
        if kind=="law":
            same([spec["script"],spec["reader"]],[picked["extra"]["laws"],picked["extra"]["audit"]],
                 "independent review of operation laws")
        source=picked["source"]
        if branch in ("caller","boundary"):
            source=picked["extra"]["caller" if branch=="caller" else "boundaryCaller"]
        if kind in ("import","client","operation"):
            same([pin for tag,pin in visible if tag=="source"],[source],"imported code")
        if branch in ("caller","boundary") and kind in ("client","import"):
            need(["header",picked["extra"]["header"]] in visible,"independent header")
            if kind=="client":
                need(["contracts",d["candidate"]["contract"]] in visible,"public contract")
        if branch in ("caller","boundary","combined"):
            need(all(pin==source for tag,pin in visible if tag=="source"),"extra client source")
        if branch=="loop":
            need(all(pin==picked["extra"]["laws"] for tag,pin in visible if tag=="law"),"unknown law")
        result[label]=dict(**node,source=source,actualClass=cls,visible=visible,**spec)
    return result


def freeze(selection,approved,plan):
    need(isinstance(plan,Plan) and key(plan.manifest)==sha(plan.pin),"frozen authorization")
    same([selection[n] for n in ("schema","status","acceptance","transferCredit","blindCredit")],
         [draw.SCHEMA,"checked-selection",False,0,0],"selection gate")
    need(set(selection["slots"])==set(selection["denominator"])==set(ROLES),"incomplete selection")
    manifest=plan.manifest
    c.fields(manifest,"selection approved roles atNs utcAtNs authority")
    sha(manifest["authority"])
    same([manifest["selection"],manifest["approved"]],[key(selection),key(approved)],"selection approval")
    need(set(approved)==set(manifest["roles"])==set(ROLES),"both populations required")
    need(integer(manifest["atNs"],1)>=selection["afterNs"] and
         integer(manifest["utcAtNs"],1)>=selection["utcAfterNs"],"role plan before selection")
    # Check all commitments before any one runner can request its own targets.
    for role in ROLES:
        member=approved[role]
        c.fields(member,"candidate inputs")
        draw.verify_role(selection,role,member["candidate"],member["inputs"])
        frozen=selection["slots"][role]["frozen"]
        s.hashes(frozen,s.INPUTS)
        package=manifest["roles"][role]
        c.fields(package,"roles proofs dependencies")
        same({k:key(x) for k,x in package.items()},{k:frozen[k] for k in package},"role inputs")


def preflight(roster,slots,selection,approved,plan):
    """Review both frozen rosters before dispatch, even if the first import later fails."""
    freeze(selection,approved,plan)
    need(set(roster)==set([*ROLES,SEAL]),"incomplete jobs")
    for role in ROLES:
        k,=roster[role]["keys"]
        item=slots[k]
        same([item["row"],item["case"]],[family(role),role],"reviewed first slot")
        role_tasks(role,item,selection,approved,plan.manifest["roles"][role])


def opening(job,selection,role,startNs,utcStartNs):
    selected=selection["slots"][role]
    return dict(review=selection["review"],command=key(job),startNs=startNs,utcStartNs=utcStartNs,
                prerequisite=key(selection),previous=selection["journal"],slot=role,
                candidate=selected["candidate"],inputs=selected["inputs"])


def prepare(job,slot,selection,approved,plan,header,prior):
    """Trusted custody boundary. Do not pass the full approval or outcome table to a worker."""
    role=slot["case"]
    draw.require_dependency(selection,header,role)
    freeze(selection,approved,plan)
    policy=dict(revision=selection["revision"],policy=key(slot),lane="sealed")
    expected=descriptor(dict(keys=["slot/"+slot["slot"]],revision=policy["revision"],lane=policy["lane"],
                             condition=None,policy=key([policy])),role)
    same([header["command"],job,slot["row"]],[key(expected),expected,family(role)],"reviewed role")
    need(header["startNs"]>=plan.manifest["atNs"] and header["utcStartNs"]>=plan.manifest["utcAtNs"],
         "premature attempt")
    tasks=role_tasks(role,slot,selection,approved,plan.manifest["roles"][role])
    need(set(prior)==(set(s.LIBS) if role==s.CLIENT else set()),"unrelated prior visibility")
    available={}
    for n in prior:
        closed=prior[n]
        need(isinstance(closed,Held),"unverified provider")
        verdict=closed.public
        same([verdict["role"],verdict["selection"],verdict["plan"]],[n,key(selection),plan.pin],"provider identity")
        need(verdict["afterNs"]<=header["startNs"] and verdict["utcAfterNs"]<=header["utcStartNs"],
             "combined before provider")
        if n in s.LIBS[:2]:
            available["external/"+n]=closed.artifacts["body.export"]
    return dict(role=role,slot=key(slot),header=header,plan=plan.pin,tasks=tasks,imports=available,
                before={n:prior[n].public["observation"] for n in prior})


@dataclass(frozen=True)
class Validated:
    """Live role-specific validator output in private custody, never a worker assertion."""
    event: dict
    pin: str


@dataclass(frozen=True)
class Custody:
    """An independently authenticated escrow statement and an execution of the public anchor."""
    statement: dict
    pin: str
    anchor: dict


@dataclass(frozen=True)
class Held:
    """Private to the supervisor until seal. Only public may cross the boundary."""
    public: dict
    artifacts: dict
    events: list
    custody: Custody


def next_target(ctx,index,available):
    """Isolated launcher gets only its own recipe and the proofs it may consume."""
    label=list(ctx["tasks"])[index]
    t=ctx["tasks"][label]
    used=[[k,available[k]] for k in t["needs"]]
    blocked=[k for k,pin in used if pin is None]
    return dict(role=ctx["role"],target=label,spec=t,imports=used,blocked=blocked,attempt=1,
                opening=key(ctx["header"]),plan=ctx["plan"],slot=ctx["slot"])


def ledger(ctx,validated):
    """Reconstruct every attempt. A semantic miss never truncates this traversal."""
    available=dict(ctx["imports"])
    events=[]
    prior=ctx["header"]
    tail=(prior["startNs"],prior["utcStartNs"])
    seen=set()
    need(len(validated)==len(ctx["tasks"]),"lost attempt")
    for i,record in enumerate(validated):
        need(isinstance(record,Validated) and key(record.event)==sha(record.pin),"missing independent observation")
        request=next_target(ctx,i,available)
        e=record.event
        t=request["spec"]
        item=request["target"]
        c.fields(e,"request authority validator state sealedNs utcSealedNs diagnostics failure execution")
        same([e["request"],e["validator"]],[key(request),t["reader"]],"actual scope, target and reader")
        # The independent receipt covers the full diagnostic vault, source, logs, charge and failure sites.
        for identifier in (record.pin,sha(e["authority"]),sha(e["diagnostics"])):
            need(identifier not in seen,"repeated target evidence")
            seen.add(identifier)
        step=e["execution"]
        if request["blocked"]:
            same([e["state"],step],["blocked",None],"unearned downstream result")
        else:
            need(e["state"] in ("proved","miss"),"skipped eligible attempt")
            c.fields(step,CLOCK+" "+METER+" command visibility ruleTable classUsed repairs attempts exit "
                     "stage object replay audit proofFiles actualInputs charge")
            tail=draw.timing(step,tail)
            same([step[k] for k in ("command","visibility","ruleTable","classUsed","repairs","attempts")],
                 [t["recipe"],key(t["visible"]),t["rules"],t["actualClass"],0,1],"attempt or class")
            same(step["actualInputs"],key(request["imports"]),"actual prior proof reuse")
            sha(step["proofFiles"])
            sha(step["charge"])
            need(type(step["exit"]) is int,"exit code")
            if e["state"]=="proved":
                same([step["exit"],step["stage"]],[0,"closed"],"unclosed proof")
                for field in ("object","replay","audit"):
                    sha(step[field])
            else:
                need(step["stage"] in ("import","proof","link","audit","replay","budget") and
                     all(step[k] is None for k in ("object","replay","audit")),"failure evidence")
        if e["state"]=="proved":
            same(e["failure"],None,"unreported failure")
            artifact=step["object"]
        else:
            artifact=None
            need(sha(e["failure"]) not in seen,"failure record alias")
            seen.add(e["failure"])
        closed=(integer(e["sealedNs"],1),integer(e["utcSealedNs"],1))
        need(tail[0]<=closed[0] and tail[1]<=closed[1],"diagnostic sealing chronology")
        tail=closed
        available[item]=artifact
        events.append(dict(role=ctx["role"],id=item,kind=t["kind"],classUsed=t["actualClass"],
                           blockedBy=request["blocked"],uses=request["imports"],record=record.pin,**e))
    return events,available,tail


def attest(role,packet):
    """No outcomes or diagnostics on the anchor command's input or output."""
    c.fields(packet,"role count chain custody opening")
    same(packet["role"],role,"metadata role")
    integer(packet["count"],1)
    for field in ("chain","custody","opening"):
        sha(packet[field])
    return dict(role=role,closed=key(packet))


def projection(role,header,records,statement):
    return dict(role=role,count=len(records),chain=key(records),custody=key(statement),opening=key(header))


def close(job,header,records,after,custody,role):
    need(isinstance(custody,Custody),"receipt not externally authenticated")
    q=custody.statement
    same(key(q),sha(custody.pin),"custody confirmation")
    c.fields(q,"role records opening diagnosticsReleased inspections authority vault")
    same([q["role"],q["records"],q["opening"],q["diagnosticsReleased"],q["inspections"]],
         [role,records,key(header),False,0],"diagnostic custody")
    need(sha(q["authority"])!=sha(q["vault"]),"custody evidence")
    packet=projection(role,header,records,q)
    summary=attest(role,packet)
    anchor=custody.anchor
    c.fields(anchor,CLOCK+" "+METER+" command stdin stdout stderr exit")
    same([anchor[k] for k in ("command","stdin","stdout","stderr","exit")],
         [key(job),c.digest(wire(packet)),c.digest(wire(summary)),c.digest(b""),0],"anchor invocation")
    end,utc=draw.timing(anchor,after)
    return dict(schema=SCHEMA,command=key(job),review=header["review"],role=role,opening=key(header),
                projection=packet,anchor=anchor,exit=0,startNs=header["startNs"],endNs=end,
                utcStartNs=header["utcStartNs"],utcEndNs=utc)


def stamp(receipt):
    return dict(command=receipt["command"],startNs=receipt["startNs"],endNs=receipt["endNs"],exit=0,
                sha256=c.digest(wire(receipt)))


def check(job,slot,selection,approved,plan,header,prior,validated,custody,before):
    """Checked evidence is provided by the isolated supervisor, including on command failures."""
    ctx=prepare(job,slot,selection,approved,plan,header,prior)
    events,artifacts,tail=ledger(ctx,validated)
    records=[v.pin for v in validated]
    receipt=close(job,header,records,tail,custody,ctx["role"])
    same(stamp(receipt),before,"role receipt")
    public=dict(schema=SCHEMA,status="held",role=ctx["role"],slot=ctx["slot"],selection=key(selection),
                revision=selection["revision"],tree=selection["tree"],review=selection["review"],command=key(job),
                observation=before["sha256"],afterNs=receipt["endNs"],utcAfterNs=receipt["utcEndNs"],
                plan=plan.pin,startNs=header["startNs"],utcStartNs=header["utcStartNs"],before=ctx["before"],
                custody=custody.pin,acceptance=False,transferCredit=0)
    return Held(public,artifacts,events,custody)


def check_held(selection,plan,approved,roster,slots,held):
    """The actual chronological order may interleave the two cohorts. Never interleave serial owners."""
    preflight(roster,slots,selection,approved,plan)
    need(set(held)==set(ROLES),"both passes and seal required")
    ids,chronology,seal_sets=set(),[],[]
    for role in ROLES:
        record=held[role]
        need(isinstance(record,Held),"missing role validation")
        pub=record.public
        job=roster[role]
        k,=job["keys"]
        target=slots[k]
        header=opening(job,selection,role,pub["startNs"],pub["utcStartNs"])
        before=dict(command=key(job),startNs=pub["startNs"],endNs=pub["afterNs"],exit=0,sha256=pub["observation"])
        prior={n:held[n] for n in s.LIBS} if role==s.CLIENT else {}
        fs="request authority validator state sealedNs utcSealedNs diagnostics failure execution".split()
        validated=[Validated({f:e[f] for f in fs}, e["record"]) for e in record.events]
        expected=check(job,target,selection,approved,plan,header,prior,validated,record.custody,before)
        same([pub,record.events,record.artifacts],[expected.public,expected.events,expected.artifacts],"retained row")
        statement=record.custody.statement
        receipts=[pub["observation"],pub["custody"],statement["vault"],statement["authority"]]
        for event in record.events:
            receipts.extend([event["record"],event["authority"],event["diagnostics"]])
            if event["failure"] is not None:
                receipts.append(event["failure"])
        for receipt in receipts:
            need(sha(receipt) not in ids,"duplicate authority, artifact or attempt receipt")
            ids.add(receipt)
        chronology.append(pub)
        seal_sets.append(dict(role=role,observation=pub["observation"],custody=pub["custody"]))
    chronology.sort(key=lambda p:p["startNs"])
    clock,utc=plan.manifest["atNs"],plan.manifest["utcAtNs"]
    for p in chronology:
        need(clock<=p["startNs"]<p["afterNs"] and utc<=p["utcStartNs"]<p["utcAfterNs"],"overlapping attempts")
        clock,utc=p["afterNs"],p["utcAfterNs"]
    for roles in (s.LIBS+[s.CLIENT],s.LOOPS):
        same([p["role"] for p in chronology if p["role"] in roles],roles,"cohort chronology")
    combined=held[s.CLIENT]
    same(combined.public["before"],{n:held[n].public["observation"] for n in s.LIBS},"provider barrier")
    for n in s.LIBS[:2]:
        same(combined.artifacts["external/"+n],held[n].artifacts["body.export"],"installed provider")
    return seal_sets,(clock,utc)


def seal(roster,slots,selection,approved,plan,held,header,custody,before):
    """Release only after all eight commitments and the joint non-inspection statement."""
    ordered,tail=check_held(selection,plan,approved,roster,slots,held)
    job=roster[SEAL]
    same(header,dict(command=key(job),review=selection["review"],selection=key(selection),plan=plan.pin,
                     startNs=integer(header["startNs"],1),utcStartNs=integer(header["utcStartNs"],1)),
         "joint opening")
    need(header["startNs"]>=tail[0] and header["utcStartNs"]>=tail[1],"early inspection")
    need(isinstance(custody,Custody),"unverified final custody")
    for name in ("vault","authority"):
        need(all(custody.statement[name] not in (h.custody.statement["vault"],h.custody.statement["authority"])
                 for h in held.values()),"reused custody")
    receipt=close(job,header,ordered,(header["startNs"],header["utcStartNs"]),custody,SEAL)
    same(stamp(receipt),before,"joint receipt")
    attempts=[e for role in ROLES for e in held[role].events]
    controls=[e for e in attempts if e["kind"]=="negative"]
    positive=[e for e in attempts if e["kind"]!="negative"]
    charges=[e["execution"] for e in attempts if e["execution"] is not None]
    charges.extend(h.custody.anchor for h in held.values())
    charges.append(custody.anchor)
    costs=dict(userUs=sum(r["userUs"] for r in charges),systemUs=sum(r["systemUs"] for r in charges),
               peakChildKiB=max(r["peakKiB"] for r in charges),
               childNs=sum(r["endNs"]-r["startNs"] for r in charges),
               observedNs=sum(h.public["afterNs"]-h.public["startNs"] for h in held.values())
                          +receipt["endNs"]-receipt["startNs"])
    need(costs["childNs"]<=costs["observedNs"],"charges outside envelopes")
    return dict(schema=CLOSED,costs=costs,status="checked-first-passes",revision=selection["revision"],tree=selection["tree"],
                review=selection["review"],command=key(job),observation=before["sha256"],selection=key(selection),
                journal=selection["journal"],plan=plan.pin,denominator=selection["denominator"],
                afterNs=receipt["endNs"],utcAfterNs=receipt["utcEndNs"],prior=ordered,attempts=positive,
                failures=[e for e in positive if e["state"]!="proved"],controls=controls,
                controlsPassed=all(e["state"]=="proved" for e in controls),
                selfAuthored=selection["selfAuthored"],acceptance=False,transferCredit=0,blindCredit=0)


def require_seal(binding,header):
    same([binding["schema"],binding["status"],binding["review"],key(binding)],
         [CLOSED,"checked-first-passes",header["review"],header["prerequisite"]],"joint first-passes release")
    need(integer(header["startNs"],1)>=binding["afterNs"] and
         integer(header["utcStartNs"],1)>=binding["utcAfterNs"],"early diagnosis or assistance")


def main():
    need(sys.flags.isolated and sys.flags.dont_write_bytecode and Path.cwd()==ROOT and Path(__file__).resolve()==ROOT/SELF
         and len(sys.argv)==3 and sys.argv[1]=="attest" and sys.argv[2] in [*ROLES,SEAL],"installed anchor")
    raw=sys.stdin.buffer.read(65537)
    need(0<len(raw)<=65536,"projection size")
    packet=json.loads(raw.decode("ascii"))
    need(wire(packet)==raw,"projection format")
    sys.stdout.buffer.write(wire(attest(sys.argv[2],packet)))


if __name__=="__main__":
    main()
