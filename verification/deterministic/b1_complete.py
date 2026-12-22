"""Two ordered delivery anchors. Consume live reader results, never execute a predecessor."""
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_coverage as c
import b1_barrier as b
import b1_checkpoint_join as cp
import b1_driver_tests as tests
import b1_outcomes as outcomes
from b1_barrier import integer, same, sha
from b1_coverage import fields, key, need

ROOT = HERE.parents[1]
SELF = c.BASE+"b1_complete.py"
SCHEMA = "theseus.b1-complete/1"
ARMS = ("fresh-B1","independent-check")
TIME = "startNs endNs utcStartNs utcEndNs userUs systemUs peakKiB"


def entries(src,matrix,slots):
    row, = [r for r in matrix["rows"] if r["id"]=="acceptance"]
    same([row[k] for k in ("phase","applications","arms","charge","controls","replay","protocol")],
         [13,["released"],ARMS,["driver-tests","all-gates","matched-exports"],
          list(tests.REFERENCES),["historical","occurrences"],"ordered"],"delivery policy")
    result=[]
    for i,arm in enumerate(ARMS):
        spec=dict(row="acceptance",case="released",edit=None,history=None,size=None,trial=1,
                  protocol="ordered",arm=arm,order=i,output="first")
        name="slot/"+key(spec)
        slot=slots[name]
        same(slot,dict(**spec,slot=key(spec),controls=row["controls"],replay=row["replay"],lane="serial",
                       policy=key(row),cohort="preserved",condition=None,input="interactive"),"delivery slot")
        owner=dict(lane="serial",policy=key(slot),revision=src["commit"])
        result.append(dict(keys=[name],policy=key([owner]),revision=src["commit"],condition=None,lane="serial",
                           output="delivery-"+arm,argv=[sys.executable,"-IB",SELF,"attest",arm],
                           env=dict(PATH="/usr/bin:/bin",LC_ALL="C.UTF-8",TZ="UTC")))
    same([k for k,v in slots.items() if v["row"]=="acceptance"],[j["keys"][0] for j in result],"delivery order")
    return result


def jobs(root,src,slots):
    need(root.is_dir() and root.is_absolute() and root.resolve()==root and not root.is_relative_to(ROOT),
         "external work root")
    for module in (sys.modules[__name__],c,c.order,b,cp,cp.stress,tests,outcomes):
        rel=SELF if module is sys.modules[__name__] else c.BASE+module.__name__+".py"
        path=ROOT/rel
        need(path==Path(module.__file__).resolve(),"adapter location")
        same(c.digest(tests.read_file(path)),src["files"][rel]["sha256"],"adapter bytes")
    local=c.BASE+"b1_impact.py"
    same(c.digest(tests.read_file(ROOT/local)),src["files"][local]["sha256"],"impact validator")
    return entries(src,c.policies()[1],slots)


@dataclass(frozen=True)
class Context:
    """Live authenticated handoffs only. No import from a worker's summary."""
    src: dict
    slots: dict
    matrix: dict
    approved: dict               # coverage.check
    table: dict                  # resolver.resolve, reviewed plan
    outer: dict                  # barrier.account or barrier.check, prefix or full
    historical: dict             # checkpoint_join.preservation reference
    edits: dict                  # edit_review.supported
    decision: dict               # decision.check
    custody: dict                # independent source isolation and frozen boundary
    readings: list               # Reading in exact owner order, excludes anchors
    impact: object = None        # From impact_evidence, only after legacy/effort
    inspections: dict = None     # Independent findings for invocation and body coverage


@dataclass(frozen=True)
class Impact:
    authority: str
    result: dict


def impact_evidence(folder,review,src,authority):
    """Private supervisor handoff after the independent legacy price reader."""
    import b1_impact
    need(Path(b1_impact.__file__).resolve()==ROOT/b1_impact.SELF,"price validator")
    return Impact(key(authority),b1_impact.verified(folder,review,src,authority))


@dataclass(frozen=True)
class Reading:
    checked: cp.Checked           # independently revalidated, complete child inventory
    workers: int
    invalidations: list           # pointers into that result
    retained: dict = None         # separately authenticated continuation identity, no new execution


def catalog(ctx):
    src,approved,table=ctx.src,ctx.approved,ctx.table
    pin=sha(approved["review"])
    same([approved["schema"],approved["status"]],["theseus.static-coverage/1","planning-only"],"review")
    same([table[k] for k in ("schema","source","review","status","conflicts","unresolved","missingInputs",
                              "execution","acceptance")],
         ["theseus.b1-resolver/1",src["commit"],pin,"reviewed-static",[],[],{},False,False],"whole resolver")
    rows=table["jobs"]
    routes=dict(approved["final"])
    same([len(routes),table["reservations"],table["boundKeys"]],[len(approved["final"])]*3,"denominator")
    same([k for e in rows for k in e["keys"]],list(routes),"ordered projection")
    for attr in ("owner","digest"):
        need(len({e[attr] for e in rows})==len(rows),"aliased "+attr)
    need(len({e["job"]["output"] for e in rows})==len(rows),"aliased output")
    for e in rows:
        cmd=e["job"]
        same([e["keys"],e["owner"],e["digest"]],[cmd["keys"],cmd["keys"][0],key(cmd)],"job identity")
        need(e["reader"] and e["controller"],"unresolved reader")
        for i,k in enumerate(e["keys"]):
            r=routes[k]
            same([r["ordinal"],r["command"],r["wave"],r["output"]],[i,e["digest"],e["wave"],cmd["output"]],
                 "job ordinal")
    anchors=entries(src,ctx.matrix,ctx.slots)
    same([e["job"] for e in rows if e["handler"]=="complete"],anchors,"anchors")
    names=[j["keys"][0] for j in anchors]
    for name in names:
        wave=routes[name]["wave"]
        same([k for k,r in routes.items() if r["wave"]==wave],[name],"anchor isolation")
        same(routes[name]["kind"],"driver","anchor delegation")
    same([rows[0]["owner"],rows[-1]["owner"]],["driver-tests",names[1]],"outer order")
    return {e["owner"]:e for e in rows}, names


def historical(ctx):
    keep,=[(k,v) for k,v in ctx.slots.items() if v["row"]=="preserve"]
    return cp.preservation(ctx.historical,ctx.approved["historical"],keep,ctx.matrix["launch"])


def prefix(ctx,book,arm,include):
    """Projection stops just before this anchor. The full reader includes it."""
    outer=ctx.outer
    name=next(k for k in book if book[k]["handler"]=="complete" and ctx.slots[k]["arm"]==arm)
    end=list(book).index(name)+int(include)
    prior=list(book)[:end]
    stamps=outer["stamps"]
    missing=[k for n in list(book)[end:] for k in book[n]["keys"]]
    same([outer[k] for k in ("schema","review","historicalCredits","acceptance","newBodyCredits","missingKeys",
                              "missingJoinCount","pilotRequired")],
         ["theseus.b1-barrier/2",ctx.approved["review"],0,False,0,missing,0,True],"barrier scope")
    same(outer["status"],("projection" if missing else "full")+"-outer-only","outer mode")
    same(list(stamps),prior,"exact owner order")
    seen=historical(ctx)
    def unique(token):
        need(sha(token) not in seen,"receipt counted twice")
        seen.add(token)
    wave=0
    start=last=0
    for n in prior:
        stamp=stamps[n]
        fields(stamp,"sha256 command exit startNs endNs")
        same([stamp["command"],stamp["exit"]],[book[n]["digest"],0],"stamped command")
        unique(stamp["sha256"])
        if wave!=book[n]["wave"]:
            need(wave<book[n]["wave"],"wave order")
            wave,start=book[n]["wave"],last
        need(start<=integer(stamp["startNs"],1)<integer(stamp["endNs"],1),"owner order")
        last=max(last,stamp["endNs"])
    for item in outer["stops"]:
        need(item["record"]["owner"]["name"] in prior,"unknown failed attempt")
        unique(item["record"]["receipt"])
    spec=ctx.table["semantic"]
    same([spec["status"],spec["count"],spec["proposedPin"],key(spec["policy"])],
         ["separate-approval-required",20,*[sha(outer["editLedger"]["authorization"])]*2],"joins authority")
    partner=cp.maintenance(outer,ctx.edits,ctx.slots,stamps)
    for token in partner["joins"]:
        unique(token)
    return prior[:-1] if include else prior,partner,seen


def boundary(ctx,book,prior):
    src,outer,decision,gate=ctx.src,ctx.outer,ctx.decision,ctx.custody
    stamps=outer["stamps"]
    owners=[k for k in prior if k in ctx.slots and ctx.slots[k]["row"]=="decision"]
    same([ctx.slots[k]["arm"] for k in owners],["fallback","candidate"],"decision owners")
    same([decision[k] for k in ("schema","status","review","revision","tree","owners","acceptance")],
         ["theseus.b1-decision/1","checked-decision",ctx.approved["review"],src["commit"],src["tree"],
          [stamps[k] for k in owners],False],"decision boundary")
    need(decision["choice"] in ("fallback","candidate") and
         all(type(decision[k]) is bool for k in ("impactMet","transferMet","eligible")) and
         (not decision["eligible"] or decision["impactMet"] and decision["transferMet"]),"decision classification")
    eligible={r["id"] for r in ctx.matrix["rows"] if r["protocol"]=="compare"}
    timed={k:s for k,s in ctx.slots.items() if s["row"] in eligible and s["protocol"]=="paired"}
    need(set(timed)<=set(prior),"paired receipts after decision")
    same(decision["pairedStamps"],{k:stamps[k] for k in timed},"paired observations")
    sha(decision["selected"])
    sha(decision["impactPin"])
    same([decision["release"],decision["assisted"]],[gate["release"],gate["assisted"]],"assistance chain")
    assisted=[k for k in prior if k in ctx.slots and ctx.slots[k]["row"]=="assist"]
    need(assisted and "first-seal" in prior,"missing release")
    same(stamps[assisted[-1]]["sha256"],gate["assisted"],"assistance boundary")
    fields(gate,"review run clock revision tree snapshot historical release assisted isolation cleanExport authority afterNs utcAfterNs")
    same([gate[k] for k in ("review","run","clock","revision","tree","snapshot","historical")],
         [ctx.approved["review"],sha(outer["run"]),sha(outer["clock"]),src["commit"],src["tree"],
          ctx.table["semantic"]["policy"]["snapshot"],key(ctx.historical)],"isolation scope")
    need(len({sha(gate[k]) for k in ("release","assisted","isolation","cleanExport","authority")})==5,"isolation")
    need(max(stamps[k]["endNs"] for k in owners)<=integer(decision["afterNs"],1)<=integer(gate["afterNs"],1)
         and integer(decision["utcAfterNs"],1)<=integer(gate["utcAfterNs"],1),"early delivery")
    return dict(scope=key(gate),decision=key(decision),commandSet=key(ctx.approved["final"]),
                controls=key(list(tests.REFERENCES)),review=ctx.approved["review"],history=key(ctx.historical),
                before=key([[n,stamps[n]] for n in prior]))


def driver(result,stamp):
    same([result["schema"],result["status"],result["observation"]],[tests.SCHEMA,"checked-observations",stamp["sha256"]],
         "driver tests")
    methods=[(s["suite"],name) for s in result["summaries"] for name in s["ids"]]
    need(len(set(methods))==len(methods)==result["methodCount"],"method count")
    for tag,(suite,method) in tests.REFERENCES.items():
        need((c.BASE+"test_b1_"+suite+".py",method) in methods,"unobserved "+tag)


def occurrences(data,stamps):
    same([data["schema"],data["status"],data["stage"],data["links"]["aggregate"],data["observation"]],
         ["theseus.b1-modeclose/1","checked-observations","root-replays",
          stamps["fresh-aggregate"]["sha256"],stamps["root-replays"]["sha256"]],"root replay scope")
    r=data["result"]
    need(r["audited"] and len(r["audited"])==len(r["origins"])==len(set(r["groups"]))==len(r["groups"]),
         "replay denominator")
    same([a["plan"] for a in r["audited"]],r["groups"],"replay targets")
    same(r["aliases"],0,"skipped bodies")
    for x,origins in zip(r["audited"],r["origins"],strict=True):
        need(origins and x["aliases"]=={} and x["root"],"unresolved payload")
        for f in ("plan","closure","imports"):
            sha(x[f])
        integer(x["slots"])
    return key(r)


def checks(ctx,entry,item,pilot):
    """One reader result per owner. Project every requested obligation, including recorded misses."""
    need(isinstance(item,Reading) and isinstance(item.checked,cp.Checked),"missing typed reader")
    obs,outer=item.checked,ctx.outer
    name=entry["owner"]
    stamp=outer["stamps"][name]
    same([obs.owner,obs.reader,obs.stamp],[name,entry["reader"],stamp],"reader identity")
    result=obs.result
    need(type(result) is dict and result,"empty reader return")
    if item.retained is not None:
        # A continuation must retain its original full barrier event. Never reference a different run.
        same(item.retained,dict(review=ctx.approved["review"],run=outer["run"],clock=outer["clock"],
                               original=stamp,reader=obs.reader,checked=key(result),
                               continuation=sha(item.retained["continuation"])),"continuation")
    if name=="driver-tests":
        driver(result,stamp)
    if name=="registry":
        same(result,{"registry":stamp["sha256"]},"registry.stage returned digest")
    if name=="root-replays":
        occurrences(result,outer["stamps"])
    if entry["reader"]=="b1_stress.check" or any(
            k in ctx.slots and ctx.slots[k]["row"].startswith("stress-") for k in entry["keys"]):
        return cp.checked_owner(obs,entry,outer["stamps"],ctx.slots,pilot,ctx.approved["review"])
    cp.require_projection(obs,entry,ctx.slots)
    same([r["key"] for r in obs.children],entry["keys"],"missing or duplicate projection")
    links=[]
    seen=set()
    for i,r in enumerate(obs.children):
        fields(r,"key policy disposition evidence controls replay")
        k=r["key"]
        slot=ctx.slots.get(k.removeprefix("confirm/"))
        state=r["disposition"]
        if slot is not None and (slot["condition"] or slot["row"]=="overlap"):
            fixed=cp.checked_owner(obs,entry,outer["stamps"],ctx.slots,pilot)
            return fixed
        same(r["policy"],key(slot) if slot else entry["job"]["policy"],"projection policy")
        need(state in ("checked","miss","manual-gap","partial","blocked","stopped","failed"),"disposition")
        if state=="checked":
            need(not result.get("failed") and not result.get("missingRoles") and not result.get("proofTimeouts")
                 and not result.get("unresolved") and result.get("coverage",True) is not False
                 and result.get("complete",True) is True and result.get("status") not in
                 ("failed","error","incomplete","blocked","proof-timeout"),"incomplete positive")
        evidence=cp.pointer(result,r["evidence"])
        need(evidence not in seen,"duplicate child evidence")
        seen.add(evidence)
        def roles(field):
            required=slot[field] if slot else []
            if state!="checked":
                # Preserve partial support in canonical order. Never infer evidence for missing roles.
                requested=[n for n,_ in r[field]]
                required=[n for n in required if n in requested]
            return cp.roles(required,r[field],result)
        links.append((k,dict(owner=name,ordinal=i,receipt=stamp["sha256"],policy=r["policy"],status=state,
                             result=key(result),evidence=evidence,controls=roles("controls"),replay=roles("replay"))))
    return dict(links)


def cover(ctx,book,prior,joins,seen,opening):
    """Use carried checkpoint projections only after checking their final source and exact observation."""
    stamps=ctx.outer["stamps"]
    names=[n for n in prior if book[n]["handler"]!="complete"]
    same([r.checked.owner for r in ctx.readings],names,"independent observations")
    records=dict(zip(names,ctx.readings,strict=True))
    release=records["first-seal"].checked.result
    same([key(release),release["observation"]],[ctx.custody["release"],stamps["first-seal"]["sha256"]],
         "first-seal handoff")
    gate=key(delivery(ctx,opening))
    confirmations=["confirm/"+k for row in c.order.CONFIRM for k,s in ctx.slots.items() if s["row"]==row]
    same([k for k in records if k.startswith("confirm/")],confirmations,"reproduction inventory")
    previous=gate
    for name in confirmations:
        result=records[name].checked.result
        same([result[k] for k in ("schema","review","prerequisite","previous","clean","command")],
             ["theseus.b1-assist/1",ctx.approved["review"],key(release),previous,gate,stamps[name]["command"]],
             "confirmation chain")
        previous=c.digest(wire(result))
        same(stamps[name]["sha256"],previous,"confirmation bytes")
    effort=records["legacy/effort"].checked.result
    same([effort[k] for k in ("schema","stage","status","revision","tree","review","command","observation","exit","acceptance")],
         ["theseus.b1-legacy-price/1","effort","checked-observations",ctx.src["commit"],ctx.src["tree"],
          ctx.approved["review"],stamps["legacy/effort"]["command"],stamps["legacy/effort"]["sha256"],0,False],
         "live effort observations")
    need(isinstance(ctx.impact,Impact),"missing independent impact check")
    impact=ctx.impact.result
    same([ctx.impact.authority,impact["schema"],key(impact),impact["acceptance"],impact["promotion"]],
         [key(effort),"theseus.b1-impact/1",ctx.decision["impactPin"],False,False],"source price drift")
    point=records["checkpoint-11"].checked.result
    same([point[k] for k in ("name","schema","status","revision","tree","review","run","clock","historical",
                              "matrix","comparison")],
         ["checkpoint-11",cp.SCHEMA,"checked-observations",ctx.src["commit"],ctx.src["tree"],
          ctx.approved["review"],ctx.outer["run"],ctx.outer["clock"],key(ctx.historical),key(ctx.matrix),joins],
         "checkpoint identity")
    for n,stage in point["supplements"].items():
        for event in stage["records"]:
            need(sha(event["observed"]) not in seen,"supplement charged twice")
            seen.add(event["observed"])
    chain=[]
    for phase in ctx.matrix["schedule"]["checkpoints"]:
        n="checkpoint-"+str(phase)
        checked=records[n].checked.result
        same([checked["previous"],checked["observation"],checked["name"]],
             [chain[-1] if chain else None,stamps[n]["sha256"],n],"checkpoint chain")
        head=prior[:prior.index(n)+1]
        same(checked["stamps"],{k:stamps[k] for k in head},"earlier receipts")
        same(checked["stops"],[x for x in ctx.outer["stops"] if x["record"]["owner"]["name"] in head],"earlier stops")
        chain.append(key(checked))
    same(list(point["supplements"]),["checkpoint-"+str(p) for p in ctx.matrix["schedule"]["checkpoints"]],
         "checkpoint extras")
    overlap,=[k for k in prior if k in ctx.slots and ctx.slots[k]["row"]=="overlap"]
    projected,owners={},[]
    for name,item in records.items():
        e=book[name]
        children=checks(ctx,e,item,[overlap,"a5-check"])
        projected.update(children)
        invalidated=[cp.pointer(item.checked.result,path) for path in item.invalidations]
        need(len(set(invalidated))==len(invalidated),"duplicate invalidation")
        owners.append(dict(owner=name,command=e["digest"],reader=e["reader"],receipt=stamps[name]["sha256"],
                           workers=integer(item.workers,1),invalidations=invalidated,children=list(children),
                           origin="retained" if item.retained else "executed",continuation=item.retained))
    due={r["id"] for r in ctx.matrix["rows"] if r.get("due",r["phase"])<=11 and r["id"]!="preserve"}
    same({k:projected[k] for k,s in ctx.slots.items() if s["row"] in due},point["observations"],"carried results")
    same(list(projected),[k for n in names for k in book[n]["keys"]],"gate projection")
    verdicts=outcomes.summarize(ctx,projected,records,joins)
    return dict(owners=owners,keys=projected,joins=joins,opening=opening,checkpoints=chain,impact=key(impact),
                outcomes=verdicts,
                dispositions=dict(Counter(r["status"] for r in projected.values())),stops=ctx.outer["stops"],
                historicalReferences=ctx.historical["receipts"],historicalCredits=0)


def wire(doc):
    return c.encode(doc)+b"\n"


def attest(arm,packet):
    fields(packet,"schema arm review evidence")
    same([packet["schema"],packet["arm"]],[SCHEMA,arm],"anchor")
    need(arm in ARMS,"unknown phase")
    sha(packet["review"])
    sha(packet["evidence"])
    return dict(observed=key(packet))


def packet(ctx,arm,body):
    return dict(schema=SCHEMA,arm=arm,review=ctx.approved["review"],evidence=key(body))


def receipt(ctx,arm,job,body,anchor,earliest):
    request=packet(ctx,arm,body)
    fields(anchor,TIME+" command stdin stdout stderr exit")
    same([anchor[k] for k in ("command","stdin","stdout","stderr","exit")],
         [key(job),c.digest(wire(request)),c.digest(wire(attest(arm,request))),c.digest(b""),0],"anchor bytes")
    need(earliest<=integer(anchor["startNs"],1)<integer(anchor["endNs"],1)
         and ctx.custody["utcAfterNs"]<=integer(anchor["utcStartNs"],1)<integer(anchor["utcEndNs"],1),
         "out of order anchor")
    integer(anchor["userUs"])
    integer(anchor["systemUs"])
    integer(anchor["peakKiB"],1)
    return dict(request=request,anchor=anchor)


def stamp(observed):
    return dict(sha256=c.digest(wire(observed)),**{k:observed["anchor"][k] for k in ("command","exit","startNs","endNs")})


def delivery(ctx,observed):
    """Sign the returned document independently before passing it to b1_assist.Session.delivery."""
    body=observed["anchor"]
    return dict(revision=ctx.src["commit"],tree=ctx.src["tree"],review=ctx.approved["review"],
                release=sha(ctx.custody["release"]),assisted=sha(ctx.custody["assisted"]),decision=key(ctx.decision),
                opening=stamp(observed)["sha256"],isolation=sha(ctx.custody["isolation"]),
                afterNs=body["endNs"],utcAfterNs=body["utcEndNs"])


def audit(ctx,job,opening,include):
    book,names=catalog(ctx)
    owner,=job["keys"]
    arm=ARMS[names.index(owner)]
    same(job,book[owner]["job"],"reviewed anchor")
    prior,joins,seen=prefix(ctx,book,arm,include)
    stamps=ctx.outer["stamps"]
    early=prior[:prior.index(names[0])] if arm==ARMS[1] else prior
    start=boundary(ctx,book,early)
    earliest=max(ctx.custody["afterNs"],max(stamps[k]["endNs"] for k in early))
    if arm==ARMS[0]:
        need(ctx.impact is None,"premature effort evidence")
        need(opening is None,"premature second anchor")
        return arm,start,earliest
    actual=receipt(ctx,ARMS[0],book[names[0]]["job"],start,opening["anchor"],earliest)
    same(actual,opening,"fresh opening")
    same(stamp(actual),stamps[names[0]],"changed delivery")
    analysis=cover(ctx,book,prior,joins,seen,actual)
    return arm,analysis,max(stamps[k]["endNs"] for k in prior)


def dispatch(ctx,job,opening=None):
    """The projection must end immediately before this job, avoiding circular stamp hashes."""
    arm,body,_=audit(ctx,job,opening,False)
    return packet(ctx,arm,body)


def check(ctx,job,opening,anchor):
    """Reconstruct against the enlarged barrier. Do not launch a job or read an old result file."""
    arm,body,earliest=audit(ctx,job,opening,True)
    observed=receipt(ctx,arm,job,body,anchor,earliest)
    same(stamp(observed),ctx.outer["stamps"][job["keys"][0]],"anchor receipt")
    if arm==ARMS[0]:
        return observed
    outer=ctx.outer
    total=outer["total"]
    counts=Counter(row["origin"] for row in body["owners"])
    counts["executed"]+=2
    same([total["owners"],total["attempts"]],
         [sum(counts.values())+len(body["joins"]["joins"]),sum(counts.values())+len(body["joins"]["joins"])+len(outer["stops"])],
         "unique outer costs")
    same([len(body["keys"])+2,total["reservationKeys"]],[ctx.table["reservations"]]*2,"all reservation keys")
    return dict(schema=SCHEMA,status="reviewed-ledger",review=ctx.approved["review"],revision=ctx.src["commit"],
                tree=ctx.src["tree"],launch=ctx.matrix["launch"],run=outer["run"],clock=outer["clock"],
                policy=outer["policy"],events=outer["events"],costs=total,scopes=outer["scopes"],
                observed=dict(counts),decision=ctx.decision,custody=ctx.custody,account=body,closing=observed,
                reservations=ctx.table["reservations"],historicalCredits=0,acceptance=False,newBodyCredits=0)


def main():
    need(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd()==ROOT and Path(__file__).resolve()==ROOT/SELF
         and len(sys.argv)==3 and sys.argv[1]=="attest","installed delivery anchor")
    raw=sys.stdin.buffer.read(4097)
    need(0<len(raw)<=4096,"packet limit")
    doc=json.loads(raw.decode("ascii"))
    need(raw==wire(doc),"canonical packet")
    sys.stdout.buffer.write(wire(attest(sys.argv[2],doc)))


if __name__=="__main__":
    main()
