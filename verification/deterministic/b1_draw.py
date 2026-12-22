"""One sealed decision at a time, using only metadata. The supervisor controls all access."""
from copy import deepcopy
from dataclasses import dataclass
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_seals as seals_api
from b1_seals import gate, s, c, ROOT, SEALS, ENGINE, CONTRACTS, CLIENT, PUBLICATION, key, need
from b1_barrier import same, integer, sha, capture

SELF = c.BASE+"b1_draw.py"
SCHEMA = "theseus.b1-selection/1"
LIMIT = 8 << 20
OWNER = gate.NEXT
CLOCK = "startNs endNs utcStartNs utcEndNs"
METER = "userUs systemUs peakKiB"


def wire(x):
    return c.encode(x)+b"\n"


def jobs(root, src, reserved):
    gate.direct(root)
    for module,path in ((sys.modules[__name__],SELF),(seals_api,seals_api.SELF),(gate,gate.SELF),
                        (s,c.BASE+"transfer/selection.py"),(gate.score,c.BASE+"transfer/public_score.py")):
        need(Path(module.__file__).resolve()==ROOT/path,"shadowed selection implementation")
        same(gate.raw(ROOT/path), src["files"][path]["sha256"], path)
    r = reserved[OWNER]
    _,matrix,_ = c.policies()
    revision = src["commit"]
    role = dict(lane="serial",revision=revision,policy=key([OWNER,key(matrix),revision]))
    same(r, dict(keys=[OWNER],lane="serial",condition=None,revision=revision,policy=key([role])), "selection role")
    return [dict(r, output=OWNER, argv=[sys.executable,"-IB",SELF,"journal"],
                 env=dict(PATH="/usr/bin:/bin", LC_ALL="C.UTF-8", TZ="UTC"))]


def establish(src, job, binding, seals, prefix, header):
    """Accept only in-memory results of b1_score.check and the four b1_seals.check calls."""
    gate.require_dependency(binding,header)
    same([job["keys"],job["revision"]],[[OWNER],src["commit"]],"selection owner")
    same([binding[k] for k in ("schema","status","selectionCommand","acceptance","transferCredit","inputClass")],
         [gate.SCHEMA,"public-prerequisite",key(job),False,0,None], "score prerequisite")
    same(list(seals),list(SEALS),"all seals")
    same(prefix["events"],[seals[k]["event"] for k in SEALS[1:]],"published events")
    policy = prefix["policy"]
    publication = seals[PUBLICATION]["publication"]
    same(key(prefix["events"][-1]),publication,"publication")
    revision = seals[ENGINE]["revision"]
    same([revision["commit"],revision["tree"]],[src["commit"],src["tree"]],"engine source")
    same(seals[ENGINE]["document"]["lock"],policy["lock"],"engine lock")
    pins = {sha(binding["observation"])}
    end = utc = 1
    for stage,result in seals.items():
        same([result[k] for k in ("stage","review","revision","transferCredit","acceptance")],
             [stage,sha(binding["review"]),revision,0,False],"earlier seal")
        clock=result["clock"]
        need(end<=clock["startNs"]<clock["endNs"] and utc<=clock["utcStartNs"]<clock["utcEndNs"],
             "seal chronology")
        end,utc=clock["endNs"],clock["utcEndNs"]
        pin=sha(result["before"]["sha256"])
        need(pin not in pins, "repeated seal")
        if stage!=ENGINE:
            same(result["event"]["evidence"],pin,"seal evidence")
        pins.add(pin)
    need(end<binding["afterNs"] and utc<binding["utcAfterNs"], "late publication")
    event=binding["event"]
    stack=event["data"]["stack"]
    need(stack in ("recorded","miss") and sha(event["evidence"]) not in pins,"public attempt")
    same(event,dict(kind="public-score",previous=publication,evidence=event["evidence"],
                    data=dict(engine=policy["lock"]["engine"],stack=stack)), "public score event")
    s.validate_publication(prefix,key(policy),publication,key(policy["lock"]))
    return pins | {event["evidence"]}


def timing(event, after):
    for f in (*CLOCK.split(),*METER.split()):
        integer(event[f],int(f not in ("userUs","systemUs")))
    need(after[0]<=event["startNs"]<event["endNs"] and
         after[1]<=event["utcStartNs"]<event["utcEndNs"],"late, concurrent or early selection step")
    return event["endNs"],event["utcEndNs"]


def decide(policy, slot, ordinal, candidate, chosen, ids, seen, prior):
    """Produce a decision rather than accepting a submitted eligibility flag."""
    x = candidate
    s.exact(x,"slot ordinal origin id family author selfAuthored fingerprints contract oracle "
              "oracleAuthor specAuthor review checks","candidate")
    pool=policy["pool"][slot]
    origin=(pool["external"]+[pool["fallback"]])[ordinal]
    same([x["slot"],x["ordinal"],x["origin"]],[slot,ordinal,origin],"requested position")
    for n in "id family author oracleAuthor specAuthor".split():
        s.token(x[n])
    for n in ("oracle","review","contract"):
        sha(x[n])
    need(x["id"] not in ids,"duplicate candidate")
    ids.add(x["id"])
    actors=policy["actors"]
    need(x["selfAuthored"] is (x["author"] in actors["team"]),"declared authorship")
    s.exact(x["checks"],s.CHECKS,"eligibility")
    need(all(type(v) is bool for v in x["checks"].values()), "non-Boolean verdict")
    why=[n for n in s.CHECKS.split() if not x["checks"][n]]
    for n in s.PRINTS.split():
        if x["fingerprints"][n] in seen[n]:
            why.append("same-"+n)
        seen[n].add(sha(x["fingerprints"][n]))
    s.hashes(x["fingerprints"],s.PRINTS)
    if x["id"] in prior:
        why.append("known-id")
    if x["selfAuthored"] != (ordinal == len(pool["external"])):
        why.append("authorship")
    if x["author"] in (x["oracleAuthor"],x["specAuthor"]) or x["oracleAuthor"]==actors["verifier"] or \
       x["oracle"] in (x["fingerprints"]["source"],x["contract"]):
        why.append("independence")
    if slot in policy["contracts"] and x["contract"] != policy["contracts"][slot]:
        why.append("contract")
    family = x["family"]
    if slot in s.LOOPS:
        if family != policy["families"][s.LOOPS.index(slot)//2]:
            why.append("family")
    elif family in policy["families"] or any(item["family"]==family for item in chosen.values()):
        why.append("family")
    return dict(candidate=key(x),reasons=why)


def script(p):
    return dict(script=p["script"],author=p["actors"]["client"],contracts=p["contracts"],
                allowed=p["lock"]["visibleInputs"])


def inputs(policy, chosen, slot, template, data):
    s.exact(data,"slot candidate firstClass frozen extra","frozen role")
    same({k:data[k] for k in template},template,"input projection")
    s.hashes(data["frozen"],s.INPUTS)
    extra = data["extra"]
    if slot in s.LIBS:
        s.hashes(extra,"header consumer caller boundaryCaller")
        need(extra["header"]!=extra["consumer"] and extra["caller"]!=extra["boundaryCaller"],
             "independent consumers")
    elif slot in s.LOOPS:
        s.exact(extra,"laws author auditor audit noInvariant noTransition","law review")
        sha(extra["laws"])
        sha(extra["audit"])
        for field in ("author","auditor"):
            s.token(extra[field])
        need(extra["auditor"] not in (extra["author"],chosen[slot]["author"],policy["actors"]["verifier"])
             and extra["noInvariant"] is True and extra["noTransition"] is True,"unverified law separation")
    else:
        same(extra,script(policy),"client script")


class Session:
    """Only metadata for the single next action is requested. An invalid step poisons this session."""
    def __init__(self, src, job, binding, seals, prefix, header):
        self.header = deepcopy(header)
        self.doc = deepcopy(prefix)
        self.policy = self.doc["policy"]
        self.pins = establish(src,job,binding,seals,prefix,header)
        self.doc["events"].append(deepcopy(binding["event"]))
        self.after=(integer(header["startNs"],1),integer(header["utcStartNs"],1))
        self.rows,panel,public=s.public()
        self.seen,_,self.prior=s.prior(self.policy["exclusions"],self.rows,panel,public)
        self.chosen,self.captured,self.ids={},{},set()
        self.rejected,self.authored,self.packets=[],[],[]
        self.pending=None
        self.ordinal=0
        self.state="active"
        gate.require_dependency(binding,header)

    def request(self):
        need(self.state=="active","closed selection")
        spec = dict(index=len(self.packets),header=key(self.header),previous=key(self.doc["events"][-1]))
        if self.pending:
            x,decision=self.pending
            kind="reject" if decision["reasons"] else "select"
            return dict(spec,kind=kind,slot=x["slot"],expected=deepcopy(decision))
        if len(self.chosen)<len(s.SLOTS):
            slot=s.SLOTS[len(self.chosen)]
            pool=self.policy["pool"][slot]
            sources=pool["external"]
            return dict(spec,kind="inspect" if self.ordinal<len(sources) else "author",slot=slot,
                        ordinal=self.ordinal,origin=(sources+[pool["fallback"]])[self.ordinal])
        if s.CLIENT not in self.chosen:
            return dict(spec,kind="instantiate",slot=s.CLIENT,
                        expected=dict(**deepcopy(script(self.policy)),providers=[self.chosen[k]["id"] for k in s.LIBS[:2]]))
        if len(self.captured)<len(s.ROSTER):
            slot=s.ROSTER[len(self.captured)]
            row="providers" if slot in s.LIBS else "loop-transfer" if slot in s.LOOPS else "combined-transfer"
            return dict(spec,kind="inputs",slot=slot,
                        expected=dict(slot=slot,candidate=key(self.chosen[slot]),firstClass=self.rows[row]["input"]))
        return dict(spec,kind="retain",expected={n:self.chosen[n]["id"] for n in s.ROSTER})

    def submit(self, observation, pin):
        """The supervisor seals each complete observation independently before any next open."""
        q=self.request()
        self.state="failed"
        packet=deepcopy(observation)
        same(key(packet),sha(pin),"unwitnessed packet")
        c.fields(packet,"request data proof "+CLOCK+" "+METER)
        same(packet["request"],q,"current request")
        need(sha(packet["proof"]) not in self.pins and pin not in self.pins and pin!=packet["proof"],
             "reused evidence")
        self.pins.update([packet["proof"],pin])
        self.after=timing(packet,self.after)
        data,kind=packet["data"],q["kind"]
        state="active"
        if kind in ("inspect","author"):
            self.pending=(data,decide(self.policy,q["slot"],q["ordinal"],data,self.chosen,self.ids,self.seen,self.prior))
            if data["selfAuthored"]:
                self.authored.append(data["id"])
        elif kind in ("select","reject"):
            same(data,q["expected"],"first-eligible decision")
            candidate,_=self.pending
            self.pending=None
            if kind=="select":
                self.chosen[q["slot"]]=candidate
                self.ordinal=0
            else:
                self.rejected.append(dict(id=candidate["id"],reasons=data["reasons"]))
                if self.ordinal==len(self.policy["pool"][q["slot"]]["external"]):
                    state="exhausted"
                self.ordinal+=1
        elif kind=="instantiate":
            s.exact(data,[*q["expected"],"id","fingerprints","oracle","oracleAuthor"],"client")
            same({k:data[k] for k in q["expected"]},q["expected"],"sealed client")
            s.token(data["id"])
            s.token(data["oracleAuthor"])
            need(data["id"] not in self.ids|self.prior and not s.register(self.seen,data["fingerprints"]),
                 "client overlap")
            need(data["oracleAuthor"] not in (data["author"],self.policy["actors"]["verifier"]) and
                 sha(data["oracle"]) not in (data["script"],data["fingerprints"]["source"]), "client oracle")
            self.chosen[s.CLIENT]=data
            self.authored.append(data["id"])
        elif kind=="inputs":
            inputs(self.policy,self.chosen,q["slot"],q["expected"],data)
            self.captured[q["slot"]]=data
        else:
            same(data,q["expected"],"positive denominator")
            state="retained"
        self.doc["events"].append(dict(kind=kind,previous=q["previous"],data=data,evidence=pin))
        self.packets.append(packet)
        self.state=state

    def expected_bindings(self):
        """Expected projection only. The custodian must supply the actual approvals independently."""
        need(self.state in ("retained","exhausted"),"incomplete selection")
        return deepcopy({n:dict(candidate=self.chosen[n],inputs=self.captured[n]) for n in self.captured})


def dispatch(root,src,job,binding,seals,prefix,header):
    expected,=jobs(root,src,{OWNER:{k:job[k] for k in ("keys","lane","revision","policy","condition")}})
    same(job,expected,"reviewed selection")
    return Session(src,job,binding,seals,prefix,header)


@dataclass(frozen=True)
class Authority:
    """Independent, contemporaneous approvals. No deserialization from the claimant's archive."""
    header: dict
    steps: list
    approved: dict
    journal: str


def summarize(doc):
    """Read-only command over a completed journal. Incomplete metadata never obtains release."""
    p,events=doc["policy"],doc["events"]
    head=key(events[-1])
    if events[-1]["kind"]=="reject":
        # Only a live authenticated reconstruction can prove the provenance pool was exhausted.
        return dict(status="incomplete",journal=head,transferCredit=0)
    need(events[-1]["kind"]=="retain","no selection tail")
    result=s.validate(doc,key(p),head,key(p["lock"]))
    return dict(status="metadata-only",journal=head,result=result,transferCredit=0)


def view(candidate, data):
    return dict(id=candidate["id"],candidate=key(candidate),inputs=key(data),
                source=candidate["fingerprints"]["source"],oracle=candidate["oracle"],
                family=candidate.get("family"),firstClass=data["firstClass"],
                frozen=data["frozen"],extra=data["extra"],selfAuthored=candidate.get("selfAuthored",True))


def close(session,authority):
    """Check both the approval handoff and the canonical proposal independently."""
    need(isinstance(authority,Authority),"missing selection authority")
    same(authority.header,session.header,"opening seal")
    same(authority.steps,[key(p) for p in session.packets],"ordered step seals")
    same(authority.approved,session.expected_bindings(),"separately checked source and input metadata")
    doc=session.doc
    same(sha(authority.journal),key(doc["events"][-1]),"journal tail seal")
    need(len(wire(doc))<=LIMIT,"oversized journal")
    summary=summarize(doc)
    complete=session.state=="retained"
    slots={n:view(row["candidate"],row["inputs"]) for n,row in authority.approved.items()}
    if complete:
        expected=dict(scope="proposed-metadata-only",transferCredit=0,stackReport=doc["events"][3]["data"]["stack"],
                      lockSha256=key(session.policy["lock"]),denominator={n:slots[n]["id"] for n in s.ROSTER},
                      rejected=session.rejected,selfAuthored=session.authored,failures=[])
        same(summary["result"],expected,"independent selection reader")
        slots={n:slots[n] for n in s.ROSTER}
    else:
        need(session.state=="exhausted" and summary["status"]=="incomplete" and not slots,
             "exhausted selection has no first pass")
    return summary,slots


def receipt(session,authority,finish,review):
    """After all witnessed captures, feed wire(session.doc) to the sole command as stdin."""
    summary,slots=close(session,authority)
    c.fields(finish,CLOCK+" "+METER)
    end,utc=timing(finish,session.after)
    head=session.header
    rows=dict(schema=SCHEMA,review=sha(review),command=head["command"],exit=0,
              startNs=head["startNs"],utcStartNs=head["utcStartNs"],endNs=end,utcEndNs=utc,finish=finish,
              authority=key(vars(authority)),header=head,root=str(ROOT),status=session.state,
              stdin=c.digest(wire(session.doc)),steps=c.digest(wire(session.packets)),
              stdout=c.digest(wire(summary)),stderr=c.digest(b""),approved=key(slots))
    return rows


def material(session,authority,finish,review):
    """Expected successful metadata artifacts, also for a charged exhausted attempt."""
    record=receipt(session,authority,finish,review)
    return {"receipt.json":wire(record),"journal.json":wire(session.doc),"steps.json":wire(session.packets),
            "stdout":wire(summarize(session.doc)),"stderr":b""}


def check(root,src,job,binding,seals,prefix,before,authority):
    """Obtain all handoffs independently. Only then consume the completed metadata archive."""
    need(isinstance(authority,Authority),"missing external authority")
    session=dispatch(root,src,job,binding,seals,prefix,authority.header)
    folder=root/OWNER
    need(folder.resolve(strict=True)==folder,"indirect selection folder")
    outer=capture(folder/"receipt.json",before["sha256"])
    same(before,dict(command=key(job),startNs=session.header["startNs"],endNs=outer["endNs"],
                     exit=0,sha256=sha(before["sha256"])),"supervisor stamp")
    packets=capture(folder/"steps.json",outer["steps"])
    need(type(packets) is list and 1<=len(packets)<=1816,"step count")
    for packet,pin in zip(packets,authority.steps,strict=True):
        session.submit(packet,pin)
    files=material(session,authority,outer["finish"],binding["review"])
    same(sorted(x.name for x in folder.iterdir()), sorted(files), "selection inventory")
    for name,raw in files.items():
        path=folder/name
        need(path.resolve(strict=True)==path and path.is_file() and path.stat().st_nlink==1 and
             path.stat().st_size==len(raw) and path.read_bytes()==raw,"changed file "+name)
    same(c.digest(files["receipt.json"]),before["sha256"],"selection receipt")
    summary,slots=close(session,authority)
    p=session.policy
    parts=[*packets,outer["finish"]]
    elapsed=outer["endNs"]-outer["startNs"]
    active=sum(r["endNs"]-r["startNs"] for r in parts)
    return dict(schema=SCHEMA,status="checked-selection" if slots else "exhausted",revision=src["commit"],
                tree=src["tree"],review=binding["review"],command=key(job),observation=before["sha256"],
                journal=authority.journal,policy=key(p),lock=key(p["lock"]),publication=seals[PUBLICATION]["publication"],
                prerequisite=key(binding),stack=binding["event"]["data"]["stack"],afterNs=outer["endNs"],
                utcAfterNs=outer["utcEndNs"],denominator={n:v["id"] for n,v in slots.items()},
                rejected=session.rejected,selfAuthored=session.authored,slots=slots,
                selectedBeforeStop={n:v["id"] for n,v in session.chosen.items()} if not slots else None,
                disposition=summary["status"],authority=outer["authority"],steps=len(packets),
                costs=dict(elapsedNs=elapsed,childrenNs=active,otherNs=elapsed-active,
                           userUs=sum(r["userUs"] for r in parts),systemUs=sum(r["systemUs"] for r in parts),
                           peakChildKiB=max(r["peakKiB"] for r in parts)),
                acceptance=False,blindCredit=0,transferCredit=0)


def verify_role(binding,role,candidate,inputs):
    """Check the separate custodian's exact data before passing it to a preparation adapter."""
    need(role in s.ROSTER and binding["status"]=="checked-selection","no eligible role")
    same(binding["slots"][role],view(candidate,inputs),"approved role")
    same([inputs["slot"],inputs["candidate"],candidate["id"]],
         [role,key(candidate),binding["denominator"][role]],"approved candidate")


def require_dependency(binding,header,role):
    """The immediate caller must additionally authenticate its own reviewed first-pass command."""
    same([binding[k] for k in ("schema","status","acceptance","transferCredit","blindCredit")],
         [SCHEMA,"checked-selection",False,0,0],"selection gate")
    need(role in s.ROSTER and set(binding["slots"])==set(s.ROSTER)==set(binding["denominator"]),"incomplete roster")
    slot=binding["slots"][role]
    start,utc=integer(header["startNs"],1),integer(header["utcStartNs"],1)
    need(header["command"]!=binding["command"] and start>=binding["afterNs"] and utc>=binding["utcAfterNs"],
         "invalid first-pass command or time")
    same(header,dict(review=binding["review"],command=sha(header["command"]),startNs=start,utcStartNs=utc,
                     prerequisite=key(binding),previous=binding["journal"],slot=role,
                     candidate=slot["candidate"],inputs=slot["inputs"]),"selection handoff")


def main():
    need(sys.argv[1:]==["journal"] and sys.flags.isolated and sys.dont_write_bytecode and
         Path.cwd()==ROOT and Path(__file__).resolve()==ROOT/SELF, "installed metadata reader only")
    raw=sys.stdin.buffer.read(LIMIT+1)
    need(0<len(raw)<=LIMIT, "journal size")
    doc=json.loads(raw.decode("ascii"))
    need(wire(doc)==raw,"noncanonical journal")
    sys.stdout.buffer.write(wire(summarize(doc)))


if __name__=="__main__":
    main()
