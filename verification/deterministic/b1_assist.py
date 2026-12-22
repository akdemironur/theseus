"""Post-release assistance and independent clean reproduction. No worker launch or blind credit."""
from copy import deepcopy
from dataclasses import dataclass
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_first as f
from b1_first import ROOT, c, draw, s, wire, key, need, same, sha, integer

SELF = c.BASE+"b1_assist.py"
SCHEMA = "theseus.b1-assist/1"
REPAIR = [*s.LIBS,s.CLIENT]
ROWS = ("automatic",*f.FAMILIES,"assist")
TAGS = {"manual-lemma","helper-registration","repair"}
CONTROLS = ["report:assisted-as-first","audit:changed-contract"]
SCORE = draw.gate.score
ORDER = ["assist-"+r for r in REPAIR]+["confirm-stack",*("confirm-"+r for r in f.ROLES),
                                         *("confirm-assist-"+r for r in REPAIR)]


def ids(slots):
    keys=[k for row in ROWS for k,v in slots.items() if v["row"]==row]
    same([slots[k]["case"] for k in keys],["stack",*f.ROLES,*REPAIR],"reproduction set")
    return keys[-len(REPAIR):]+["confirm/"+k for k in keys]


def scope(src,slots,matrix):
    """Rebuild the underlying first and ordered rows before deriving reproduction reservations."""
    same(list(c.order.CONFIRM),list(ROWS),"confirmation policy")
    rows=[r for r in matrix["rows"] if r["id"] in ROWS]
    need([r["id"] for r in rows]==list(ROWS) and rows[-1]["controls"]==CONTROLS,"row scope")
    expected={"slot/"+v["slot"]:v for v in c.slots(dict(matrix,rows=rows),[])}
    same({k:v for k,v in slots.items() if v["row"] in ROWS},expected,"underlying slots")
    result={}
    for name,k in zip(ORDER,ids(slots),strict=True):
        u=slots[k.removeprefix("confirm/")]
        revision=src["commit"]
        base=dict(revision=revision,lane=u["lane"],policy=key(u))
        if k.startswith("confirm/"):
            base=dict(revision=revision,lane="serial",policy=key(["reproduction",base]))
        need(base["lane"]=="serial" and u["condition"] is None,"unexpected lane")
        result[name]=dict(keys=[k],revision=revision,lane="serial",condition=None,policy=key([base]),output=name,
                          argv=[sys.executable,"-IB",SELF,"attest",name],env=dict(PATH="/usr/bin:/bin",LC_ALL="C.UTF-8",TZ="UTC"))
    return result


def jobs(root,src,reserved,slots):
    draw.gate.direct(root)
    for path,module in ((SELF,__file__),(f.SELF,f.__file__),(draw.SELF,draw.__file__),
                        (draw.gate.SELF,draw.gate.__file__),(c.BASE+"transfer/public_score.py",SCORE.__file__)):
        need(Path(module).resolve()==ROOT/path,"installation")
        same(draw.gate.raw(ROOT/path),src["files"][path]["sha256"],path)
    result=scope(src,slots,c.policies()[1])
    for job in result.values():
        k,=job["keys"]
        same({f:job[f] for f in "keys revision lane condition policy".split()},reserved[k],"reservation")
    return list(result.values())


def chain(slots):
    """Existing order guarantees the decision and clean opening between the two series."""
    names=ids(slots)
    pre=[f.SEAL,*names[:4]]
    post=names[4:]
    return [[x,y] for group in (pre,post) for x,y in zip(group,group[1:])]


@dataclass(frozen=True)
class Evidence:
    """Pin supplied independently from the corresponding role validator, never the worker."""
    payload: dict
    pin: str


def authenticated(item):
    need(isinstance(item,Evidence) and key(item.payload)==sha(item.pin),"independent evidence required")
    return deepcopy(item.payload)


def same_contract(frozen,offered):
    same(offered,frozen,"changed contract")


def attribution(original,reported):
    same(reported,original,"assisted as first")


def tests(contract,first):
    """Exercise exact assistance policy failures, including a role with no prior misses."""
    results={}
    for k,op,old,new,why in (
        (CONTROLS[0],attribution,first,dict(first,assist=True),"assisted as first"),
        (CONTROLS[1],same_contract,contract,key(["changed",contract]),"changed contract")):
        op(old,old)
        try:
            op(old,new)
        except ValueError as exc:
            same(str(exc),"wrong "+why,"control cause")
            results[k]=dict(before=key(old),mutation=key(new),rejection=str(exc))
        else:
            raise ValueError("accepted "+k)
    return results


def stack(first,review,slot):
    """Join the independent finite-open reader with a separate input-level audit and exact role coverage."""
    data=authenticated(review)
    c.fields(data,"first manifest roles failures controls authority")
    same(data["first"],key(first),"public trial")
    context=data["manifest"]
    same(SCORE.d.key(context),first["context"],"public manifest")
    same([context["selection"],context["cases"]["finite-open"]["root"],context["limits"]["fresh"]],
         [["finite-open"],"LinkedRows",False],"public recipe")
    sha(data["authority"])
    same(sorted(data["roles"]),sorted(slot["replay"]),"public stack obligations")
    same(sorted(data["controls"]),sorted(slot["controls"]),"public negatives")
    for name,r in {**data["roles"],**data["controls"]}.items():
        c.fields(r,"claim script level visibility reader state charge evidence rejected")
        for k in ("claim","script","visibility","reader","charge","evidence"):
            sha(r[k])
        need(r["state"] in ("proved","miss","blocked"),"public disposition")
        need(r["level"] in f.TIER[:1 if name=="client" else 2],"ineligible public class")
        if name in slot["controls"] and r["state"]=="proved":
            same(r["rejected"],name,"public control cause")
        else:
            same(r["rejected"],None,"unexpected rejection")
    losses=[k for k,r in {**data["roles"],**data["controls"]}.items() if r["state"]!="proved"]
    same(sorted(data["failures"]),sorted(losses),"public failures")
    for v in data["failures"].values():
        sha(v)
    same(first["disposition"],"failed" if losses else "ok","original public disposition")
    return dict(context={k:v for k,v in context.items() if k!="directory"},
                roles={k:{f:r[f] for f in ("claim","script","level","visibility","reader","state")}
                       for k,r in {**data["roles"],**data["controls"]}.items()},failures=data["failures"])


def capsule(spec):
    # No proof choice can change a claim, representation, budget, registered engine or lookup order.
    return {k:spec[k] for k in ("claim","reader","rules","budget","recipe","source","needs","visible")}


def amend(spec,delta,role):
    if delta is None:
        return spec
    c.fields(delta,"base script extra priced proofFiles before after")
    sha(delta["proofFiles"])
    same(delta["base"],key(spec),"wrong previous task")
    need(spec["kind"] not in ("negative","import","install","export","audit") and
         spec["branch"]!="combined","fixed endpoint or presealed client")
    need(sha(delta["script"])!=spec["script"] and type(delta["extra"]) is list,"no proof change")
    seen={p for _,p in spec["visible"]}
    extra=[["repair",delta["script"]],*delta["extra"]]
    for tag,pin in extra:
        need(tag in TAGS and sha(pin) not in seen and pin!=spec["script"],"unreviewed extra")
        seen.add(pin)
        if tag=="helper-registration":
            need(role in s.LIBS and spec["branch"]=="body","no client registrations")
    before,after=delta["before"],delta["after"]
    need(type(before) is type(after) is dict and before.keys()<=after.keys(),"missing proof input")
    for name in after:
        need(c.label(name) and name.endswith(".lean"),"nonlocal proof edit")
        sha(after[name])
    same(key(after),delta["proofFiles"],"repaired manifest")
    changed=[name for name in before if before[name]!=after[name]]
    need(len(changed)==1,"one replaced proof per target")
    main=changed[0]
    same([before[main],after[main]],[spec["script"],delta["script"]],"script substitution")
    same(sorted(after[k] for k in after.keys()-before.keys()),sorted(p for _,p in delta["extra"]),"unlisted helper")
    same(sorted(delta["priced"]),sorted(pin for _,pin in extra),"unpriced repairs")
    for pin in delta["priced"].values():
        sha(pin)
    return dict(spec,script=delta["script"],visible=spec["visible"]+extra,actualClass="interactive")


def comparable(e):
    x=e["execution"]
    return [e["state"],e["blockedBy"],e["classUsed"],e["kind"],e["validator"],
            None if x is None else [x["exit"],x["stage"],x["proofFiles"]]]


def begin_time(data,after):
    start=(integer(data["startNs"],1),integer(data["utcStartNs"],1))
    need(start[0]>=after[0] and start[1]>=after[1],"overlap or early release")
    return start


def attest(name,packet):
    c.fields(packet,"name header chain count records")
    need(name in ORDER and packet["name"]==name,"wrong command")
    integer(packet["count"],1)
    for field in ("header","chain","records"):
        sha(packet[field])
    return dict(name=name,closed=key(packet))


def guard(fn):
    """A malformed submission cannot be silently retried in the same custody chain."""
    from functools import wraps
    @wraps(fn)
    def wrapped(self,*args,**kwargs):
        need(not self.failed,"invalidated session")
        self.failed=True
        result=fn(self,*args,**kwargs)
        self.failed=False
        return result
    return wrapped


class Session:
    """Only the supervisor holds this object. Recreate it with the original checked seals for reading."""
    def __init__(self,src,slots,matrix,selection,approved,plan,release,score,public,review,issues):
        # The three in-memory prerequisites come from b1_score.check, b1_draw.check and b1_first.seal.
        slots,selection,approved,plan,release,public=deepcopy((slots,selection,approved,plan,release,public))
        self.jobs=scope(src,slots,matrix)
        self.slots=slots
        roster=f.scope(src,slots,matrix)
        f.preflight(roster,slots,selection,approved,plan)
        same([release["schema"],release["status"],release["selection"],release["plan"],release["review"],
              release["command"],release["denominator"],release["revision"],release["tree"]],
             [f.CLOSED,"checked-first-passes",key(selection),plan.pin,selection["review"],key(roster[f.SEAL]),
              selection["denominator"],src["commit"],src["tree"]],"release")
        same([key(score),score["status"],score["event"]["evidence"],score["head"],score["review"]],
             [selection["prerequisite"],"public-prerequisite",key(public),public["firstClose"],selection["review"]],
             "public attempt")
        same([public["schema"],public["case"],public["revision"]["commit"],public["revision"]["tree"],
              public["lock"],public["policy"],public["publication"],public["engine"],public["disposition"]],
             [SCORE.SCHEMA,"finite-open",src["commit"],src["tree"],selection["lock"],selection["policy"],
              selection["publication"],score["event"]["data"]["engine"],
              "ok" if selection["stack"]=="recorded" else "failed"],"public witness")
        self.automatic=next(x for x in slots.values() if x["row"]=="automatic")
        self.public=public
        self.base=stack(public,review,self.automatic)
        self.directory=review.payload["manifest"]["directory"]
        self.selection=selection
        self.contracts={n:approved[n]["candidate"]["contract"] for n in s.LIBS}
        self.contracts[s.CLIENT]=key(approved[s.CLIENT]["inputs"]["extra"]["contracts"])
        self.release=release
        self.tail=(release["afterNs"],release["utcAfterNs"])
        self.jobsDone={}
        self.failed=False
        self.first={}
        self.tasks={}
        report=authenticated(issues)
        c.fields(report,"seal signatures authority charge "+f.CLOCK+" "+f.METER)
        same(report["seal"],key(release),"diagnostic release")
        self.tail=draw.timing(report,self.tail)
        sha(report["charge"])
        self.diagnostics=report
        self.issues=dict(report["signatures"])
        self.used={review.pin,review.payload["authority"],issues.pin,release["observation"]}
        self.fresh(report["authority"])
        self.head=issues.pin
        self.clean=None
        self.steps=None
        events=release["attempts"]+release["controls"]
        same(sorted(self.issues),sorted(e["record"] for e in events if e["state"]=="miss"),"miss signatures")
        for role in f.ROLES:
            ts=f.role_tasks(role,slots[roster[role]["keys"][0]],selection,approved,plan.manifest["roles"][role])
            es=[e for e in events if e["role"]==role]
            same([e["id"] for e in es],list(ts),"lost prior task")
            for e in es:
                if e["failure"] is not None:
                    self.used.add(e["failure"])
                self.used.update([e["record"],e["authority"],e["diagnostics"]])
                if e["state"]=="miss":
                    sha(self.issues[e["record"]])
            self.first[role]=es
            self.tasks[role]=ts

    def fresh(self,pin):
        need(sha(pin) not in self.used,"reused evidence")
        self.used.add(pin)

    @guard
    def decision(self):
        """Snapshot the reviewed work before opening any confirmation."""
        same(list(self.jobsDone),ORDER[:4],"incomplete assistance")
        need(self.clean is None and self.steps is None,"decision order")
        return deepcopy(dict(release=self.release,diagnostics=self.diagnostics,public=self.public,base=self.base,
                             jobs=self.jobsDone,head=self.head,afterNs=self.tail[0],utcAfterNs=self.tail[1]))

    @guard
    def delivery(self,record):
        """A separately authenticated B1 decision and clean start, after all assistance."""
        need(list(self.jobsDone)==ORDER[:4] and self.clean is None and self.steps is None,"delivery order")
        gate=authenticated(record)
        c.fields(gate,"revision tree review release assisted decision opening isolation afterNs utcAfterNs")
        same([gate[k] for k in ("revision","tree","review","release","assisted")],
             [self.release["revision"],self.release["tree"],self.release["review"],key(self.release),self.head],
             "clean boundary")
        for k in ("decision","opening","isolation"):
            self.fresh(gate[k])
        self.tail=begin_time(dict(startNs=gate["afterNs"],utcStartNs=gate["utcAfterNs"]),self.tail)
        self.clean=self.head=record.pin

    @guard
    def open(self,job,startNs,utcStartNs,workspace):
        name=ORDER[len(self.jobsDone)]
        same(job,self.jobs[name],"post-release command")
        need(self.steps is None and (self.clean is not None)==name.startswith("confirm-"),"wrong phase")
        self.fresh(workspace)
        head=dict(name=name,review=self.release["review"],command=key(job),prerequisite=key(self.release),
                  previous=self.head,clean=self.clean,workspace=workspace,startNs=startNs,utcStartNs=utcStartNs)
        f.require_seal(self.release,head)
        self.tail=begin_time(head,self.tail)
        self.header=head
        self.steps=[]
        self.interactive=set()
        self.artifacts={}
        self.charges=[]
        self.role=self.slots[job["keys"][0].removeprefix("confirm/")]["case"]
        self.assisted="assist-" in name
        self.expected=[]
        self.controls={}
        if self.role!="stack":
            if self.role==s.CLIENT:
                prefix="confirm-" if self.clean else ""
                prefix+="assist-" if self.assisted else ""
                self.artifacts={"external/"+r:self.jobsDone[prefix+r]["artifacts"]["body.export"] for r in s.LIBS[:2]}
                for r in s.LIBS[:2]:
                    if "body.export" in self.jobsDone[prefix+r]["interactive"]:
                        self.interactive.add("external/"+r)
            if self.assisted:
                self.controls=tests(self.contracts[self.role],self.original())
            self.expected=(self.jobsDone["assist-"+self.role]["events"] if self.assisted and self.clean
                           else self.first[self.role])
        return deepcopy(head)

    def original(self):
        return dict(first=key(self.first[self.role]),misses=[r["record"] for r in self.first[self.role]
                    if r["state"]!="proved"],credit=0)


    def task(self,change=None):
        """Only the returned request may reach the worker. Never expose the expected result or issue."""
        need(self.steps is not None and self.role!="stack","not an open transfer job")
        pos=len(self.steps)
        i=sum(not x["again"] for x in self.steps)
        original=self.first[self.role][i]
        name=original["id"]
        base=self.tasks[self.role][name]
        prev=self.steps[-1] if self.steps and self.steps[-1]["again"] else original
        attempt=prev["attempt"]+1 if prev is not original else 1
        delta=None
        if self.clean:
            need(change is None,"no new assistance on reproduction")
            if self.assisted:
                delta=self.expected[pos]["delta"]
        elif change is not None:
            note=authenticated(change)
            c.fields(note,"opening record diagnostic stage issue analysis charge delta authority "+f.CLOCK+" "+f.METER)
            need(original["state"]!="proved" and prev["state"]=="miss","repair without a concrete miss")
            same([note[k] for k in ("opening","record","diagnostic","stage","issue")],
                 [key(self.header),prev["record"],prev["diagnostics"],prev["execution"]["stage"],
                  self.issues[prev["record"]]],"wrong diagnosis")
            need(note["stage"] in ("proof","link","budget"),"requires a distinct corrected round")
            for k in ("analysis","charge","authority"):
                sha(note[k])
            draw.timing(note,self.tail)
            delta=note["delta"]
            need(delta is not None,"empty repair")
        if attempt>1:
            need(delta is not None and delta!=prev["delta"],"repeated attempt or undeclared retry")
        spec=amend(base,delta,self.role)
        if delta is not None:
            initial=original["execution"] or next((e["execution"] for e in self.steps if
                                                 e["id"]==name and e["execution"] and not e["delta"]),None)
            need(initial and key(delta["before"])==initial["proofFiles"],"changed original proof files")
            hidden={x["source"] for x in self.selection["slots"].values()}
            hidden.update(x["oracle"] for x in self.selection["slots"].values())
            need(not hidden.intersection(delta["priced"]),"private source or oracle as repair")
        imports=[[k,self.artifacts[k]] for k in base["needs"]]
        if self.interactive.intersection(base["needs"]):
            spec=dict(spec,actualClass="interactive")
        blocked=[k for k,pin in imports if pin is None]
        if blocked:
            need(delta is None or self.clean,"cannot repair blocked dependency")
        return dict(role=self.role,target=name,attempt=attempt,opening=key(self.header),spec=deepcopy(spec),
                    plan=self.release["plan"],selection=self.release["selection"],contract=self.contracts.get(self.role),
                    imports=imports,blocked=blocked,delta=deepcopy(delta),immutable=key(capsule(base)))

    @guard
    def submit(self,record,change=None):
        q=self.task(change)
        e=authenticated(record)
        spec=q["spec"]
        c.fields(e,"request validator authority diagnostics failure issue state execution sealedNs utcSealedNs again "
                   "script immutable contract original")
        same_contract(q["contract"],e["contract"])
        attribution(self.original(),e["original"])
        same([e["script"],e["immutable"]],[spec["script"],q["immutable"]],"changed script or scope")
        same([e["request"],e["validator"]],[key(q),spec["reader"]],"target or reader")
        if change is not None:
            self.fresh(change.pin)
            self.fresh(change.payload["authority"])
            self.tail=draw.timing(change.payload,self.tail)
            self.charges.append(change.payload)
        for pin in (record.pin,e["authority"],e["diagnostics"]):
            self.fresh(pin)
        x=e["execution"]
        state=e["state"]
        artifact=None
        orig=next(v for v in self.first[self.role] if v["id"]==q["target"])
        if q["blocked"]:
            same([state,x],["blocked",None],"blocked attempt")
        else:
            need(state in ("proved","miss"),"unattempted")
            c.fields(x,f.CLOCK+" "+f.METER+" command visibility ruleTable classUsed repairs attempts exit "
                     "stage object replay audit proofFiles actualInputs charge")
            self.tail=draw.timing(x,self.tail)
            self.charges.append(x)
            same([x[k] for k in ("command","visibility","ruleTable","classUsed","repairs","attempts","actualInputs")],
                 [spec["recipe"],key(spec["visible"]),spec["rules"],spec["actualClass"],int(q["delta"] is not None),
                  1,key(q["imports"])],"attempt, scope or cost marker")
            sha(x["proofFiles"])
            if q["delta"] is not None:
                same(x["proofFiles"],q["delta"]["proofFiles"],"wrong repaired files")
            elif orig["execution"] is not None:
                same(x["proofFiles"],orig["execution"]["proofFiles"],"unpriced proof change")
            sha(x["charge"])
            if state=="proved":
                same([x["stage"],x["exit"]],["closed",0],"failed check")
                artifact=sha(x["object"])
                sha(x["replay"])
                sha(x["audit"])
            else:
                need(type(x["exit"]) is int and x["stage"] in ("import","proof","link","audit","replay","budget") and
                     all(x[k] is None for k in ("object","replay","audit")),"miss with credit")
        if state!="proved":
            self.fresh(e["failure"])
        else:
            same(e["failure"],None,"failure on success")
        if state=="miss":
            self.issues[record.pin]=sha(e["issue"])
        else:
            same(e["issue"],None,"spurious diagnostic")
        need(type(e["again"]) is bool and (not e["again"] or (self.assisted and state=="miss")),"hidden retry")
        self.tail=begin_time(dict(startNs=e["sealedNs"],utcStartNs=e["utcSealedNs"]),self.tail)
        item=dict(id=q["target"],record=record.pin,attempt=q["attempt"],kind=spec["kind"],blockedBy=q["blocked"],
                  classUsed=spec["actualClass"],delta=q["delta"],change=change.pin if change else None,**e)
        if not self.clean and q["delta"] is None and state=="proved" and orig["state"]=="miss":
            raise ValueError("unexplained reversal of a miss")
        if self.clean:
            old=self.expected[len(self.steps)]
            same([item["id"],comparable(item),item["again"],e["issue"]],
                 [old["id"],comparable(old),old.get("again",False),self.issues.get(old["record"])],
                 "not the same attempt")
        self.steps.append(item)
        if not e["again"]:
            self.artifacts[item["id"]]=artifact
            if item["classUsed"]=="interactive":
                self.interactive.add(item["id"])

    @guard
    def stack(self,report,review,child):
        """Consume public_score.receipt for a distinct isolated directory, with its trusted child telemetry."""
        need(self.steps==[] and self.role=="stack","unexpected public result")
        proof=report["first"]
        same([report[k] for k in ("attempts","requestedFreshReplay","head","transferCredit","inputClass")],
             [[proof["disposition"]],False,proof["firstClose"],0,None],"single public attempt")
        same({**proof,"firstClose":self.public["firstClose"],"context":self.public["context"]},
             self.public,"changed public inputs")
        same(report["event"],dict(kind="public-score",previous=proof["publication"],evidence=key(proof),
             data=dict(engine=proof["engine"],stack="recorded" if proof["disposition"]=="ok" else "miss")),
             "public confirmation event")
        self.fresh(proof["firstClose"])
        need(proof["firstClose"]!=self.public["firstClose"],"old public tree")
        same(stack(proof,review,self.automatic),self.base,"public reproduction")
        self.fresh(review.pin)
        self.fresh(review.payload["authority"])
        path=review.payload["manifest"]["directory"]
        need(path!=self.directory,"shared stack output")
        x=authenticated(child)
        c.fields(x,f.CLOCK+" "+f.METER+" report review opening authority exit")
        same([x["report"],x["review"],x["opening"]],[key(report),review.pin,key(self.header)],"reproduction child")
        need(type(x["exit"]) is int and (x["exit"]==0)==(proof["disposition"]=="ok"),"public exit")
        self.fresh(child.pin)
        self.fresh(x["authority"])
        self.tail=draw.timing(x,self.tail)
        self.charges.append(x)
        self.steps.append(dict(id="finite-open",state="proved" if not self.base["failures"] else "miss",
                               report=key(report),review=review.pin,child=child.pin))

    def packet(self):
        if self.role=="stack":
            need(len(self.steps)==1,"public control missing")
        else:
            same([e["id"] for e in self.steps if not e["again"]],list(self.tasks[self.role]),"incomplete task list")
            if self.clean:
                same(len(self.steps),len(self.expected),"unreproduced trial")
        return dict(name=self.header["name"],header=key(self.header),chain=self.head,count=len(self.steps),
                    records=key([self.steps,self.controls]))

    def receipt(self,anchor):
        packet=self.packet()
        c.fields(anchor,f.CLOCK+" "+f.METER+" command stdin stdout stderr exit")
        same([anchor[k] for k in ("command","stdin","stdout","stderr","exit")],
             [self.header["command"],c.digest(wire(packet)),c.digest(wire(attest(packet["name"],packet))),
              c.digest(b""),0],"attestation")
        end,utc=draw.timing(anchor,self.tail)
        failed=[e["id"] for e in self.steps if e["state"]!="proved" and not e.get("again")]
        rows=[*self.charges,anchor]
        cost=dict(userUs=sum(x["userUs"] for x in rows),systemUs=sum(x["systemUs"] for x in rows),
                  peakChildKiB=max(x["peakKiB"] for x in rows),childNs=sum(x["endNs"]-x["startNs"] for x in rows),
                  elapsedNs=end-self.header["startNs"])
        return dict(schema=SCHEMA,**self.header,endNs=end,utcEndNs=utc,exit=0,anchor=anchor,packet=packet,
                    original=self.original() if self.role!="stack" else key(self.public),
                    unresolved=failed,controls=self.controls,costs=cost,blindCredit=0,acceptance=False)

    @guard
    def check(self,anchor,stamp):
        row=self.receipt(anchor)
        same(stamp,f.stamp(row),"job receipt")
        self.fresh(stamp["sha256"])
        self.tail=(row["endNs"],row["utcEndNs"])
        self.head=stamp["sha256"]
        self.jobsDone[row["name"]]=dict(receipt=row,events=self.steps,artifacts=self.artifacts,charges=self.charges,
                                         interactive=sorted(self.interactive))
        self.steps=None
        return deepcopy(row)

    @guard
    def summary(self):
        same(list(self.jobsDone),ORDER,"unconfirmed original or assistance")
        first=self.release
        return dict(first=key(first),diagnostics=self.diagnostics,attempts=first["attempts"],failures=first["failures"],controls=first["controls"],
                    denominators=first["denominator"],selfAuthored=first["selfAuthored"],public=self.public,
                    assessed={k:v["receipt"] for k,v in self.jobsDone.items()},clean=self.clean,
                    allReproduced=True,completeAfterAssistance=all(not self.jobsDone[k]["receipt"]["unresolved"]
                    for k in ORDER[:4]),acceptance=False,transferCredit=0,blindCredit=0)


if __name__=="__main__":
    need(len(sys.argv)==3 and sys.argv[1]=="attest" and sys.flags.isolated and sys.dont_write_bytecode and
         Path.cwd()==ROOT and Path(__file__).resolve()==ROOT/SELF,"installed reader")
    raw=sys.stdin.buffer.read(8193)
    need(0<len(raw)<=8192,"input bound")
    obj=json.loads(raw.decode("ascii"))
    need(raw==wire(obj),"canonical JSON")
    sys.stdout.buffer.write(wire(attest(sys.argv[2],obj)))
