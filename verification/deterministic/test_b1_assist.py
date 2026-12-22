"""Invented clocks, isolated components and transfer metadata. No children or file fixtures."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest


def forbid(event,_):
    if event.startswith(("subprocess.","os.exec","os.spawn","os.fork","os.system","os.posix_spawn","socket.")):
        raise AssertionError(event)


sys.addaudithook(forbid)
sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_assist as a
import test_b1_first as prior
from b1_assist import f, c, s, key, wire


def sealed(data):
    return a.Evidence(data,key(data))


def policy():
    m=prior.policy()
    m["rows"].insert(0,dict(id="automatic",applications=["stack"],protocol="first",input=f.TIER[1],
          replay="view operation provider sequence client link adequacy witness".split(),arms=["unassisted"],
          controls=["audit:repair","audit:hidden-helper"]))
    m["rows"].append(dict(id="assist",applications=a.REPAIR,protocol="ordered",input="interactive",
          arms=["post-seal"],controls=a.CONTROLS,replay="operation client link adequacy witness".split()))
    m["cases"]["stack"]=dict(cohort="public")
    m["protocols"]["ordered"]=dict(order="manifest",lane="serial",repeats=1)
    return m


def public(src,slot,folder,miss):
    context=dict(selection=["finite-open"],cases={"finite-open":{"root":"LinkedRows"}},
                 directory=folder,limits=dict(fresh=False))
    first=dict(schema=a.SCORE.SCHEMA,revision=src.copy(),policy=key("policy"),lock=key("lock"),engine=key("engine"),
               publication=key("pub"),case="finite-open",context=a.SCORE.d.key(context),
               firstClose=key([folder,"head"]),disposition="failed" if miss else "ok")
    def row(n):
        return dict(level=f.TIER[int(n!="client")],claim=key([n,"claim"]),script=key([n,"script"]),reader=key([n,"reader"]),
                    visibility=key([n,"visible"]),rejected=n if n in slot["controls"] else None,state="miss" if miss and n=="operation" else "proved",
                    charge=key([folder,n,"cost"]),evidence=key([folder,n,"authority"]))
    review=sealed(dict(roles={k:row(k) for k in slot["replay"]},controls={k:row(k) for k in slot["controls"]},
                       first=key(first),manifest=context,failures={"operation":key("fail")} if miss else {},
                       authority=key([folder,"inspection"])))
    event=dict(kind="public-score",previous=first["publication"],evidence=key(first),
               data=dict(engine=first["engine"],stack="miss" if miss else "recorded"))
    return dict(first=first,head=first["firstClose"],event=event,attempts=[first["disposition"]],
                requestedFreshReplay=False,inputClass=None,transferCredit=0),review


def setup(public_miss=False):
    g=prior.Fixture()
    m=policy()
    g.src["tree"]=g.selection["tree"]
    g.slots={"slot/"+u["slot"]:u for u in c.slots(m,[])}
    g.roster=f.scope(g.src,g.slots,m)
    stack,review=public(g.src,next(iter(g.slots.values())),"original",public_miss)
    score=dict(event=stack["event"],review=g.selection["review"],head=stack["head"],status="public-prerequisite")
    g.selection.update(prerequisite=key(score),lock=key("lock"),policy=key("policy"),publication=key("pub"),
                       stack=score["event"]["data"]["stack"])
    manifest=dict(g.plan.manifest,selection=key(g.selection))
    g.plan=f.Plan(manifest,key(manifest))
    def miss_kind(label,e):
        if e["state"]=="miss":
            e["execution"]["stage"]="proof"
            spec=g.packages[n]["proofs"][label]
            e["execution"]["proofFiles"]=key({"Main.lean":spec["script"],"Common.lean":key("common")})
    for n in f.ROLES:
        g.one(n,{s.LIBS[0]:"body.operation.f0",s.LOOPS[1]:"loop.invariant"}.get(n),miss_kind)
    joint=g.release()
    signatures={e["record"]:key([e["role"],e["id"],"site"]) for e in joint["failures"] if e["state"]=="miss"}
    issues=sealed(dict(seal=key(joint),authority=key("inspector"),charge=key("analysis"),
                       **prior.clock(joint["afterNs"]+1),signatures=signatures))
    return a.Session(g.src,g.slots,m,g.selection,g.approved,g.plan,joint,score,stack["first"],review,issues)


def open_next(z):
    job=z.jobs[a.ORDER[len(z.jobsDone)]]
    z.open(job,*z.tail,key(["workspace",job]))


def diagnose(z,i=1):
    request=z.task() if i==1 else None
    old=next(e for e in z.first[z.role] if e["id"]==request["target"]) if i==1 else z.steps[-1]
    pin=lambda n:key([z.header,n,i])
    before={"Main.lean":z.tasks[z.role][old["id"]]["script"],"Common.lean":key("common")}
    after={**before,"Main.lean":pin("edited"),"Extra.lean":pin("lemma")}
    delta=dict(before=before,after=after,proofFiles=key(after),base=key(z.tasks[z.role][old["id"]]),
               script=pin("edited"),extra=[["manual-lemma",pin("lemma")]],
               priced={pin("edited"):pin("bill"),pin("lemma"):pin("lemma bill")})
    return sealed(dict(**prior.clock(z.tail[0]),opening=key(z.header),record=old["record"],diagnostic=old["diagnostics"],
                       issue=z.issues[old["record"]],stage=old["execution"]["stage"],analysis=pin("review"),
                       charge=pin("cost"),authority=pin("auth"),delta=delta))


def attempt(z,change=None,again=False):
    q=z.task(change)
    tag,spec=q["target"],q["spec"]
    old=z.expected[len(z.steps)] if z.clean else None
    state=old["state"] if old else ("miss" if again else "proved")
    blocked=state=="blocked"
    proved=state=="proved"
    pin=lambda n:key([q,n])
    event_time=z.tail[0]+(3 if change else 0)
    orig=next(v for v in z.first[z.role] if v["id"]==tag)
    files=(q["delta"]["proofFiles"] if q["delta"] else orig["execution"]["proofFiles"]
           if orig["execution"] is not None else old["execution"]["proofFiles"] if old and not blocked else pin("files"))
    step=None if blocked else dict(**prior.clock(event_time),
            command=spec["recipe"],visibility=key(spec["visible"]),ruleTable=spec["rules"],classUsed=spec["actualClass"],
            repairs=int(q["delta"] is not None),attempts=1,exit=0 if proved else 1,stage="closed" if proved else "proof",
            object=pin("object") if proved else None,replay=pin("play") if proved else None,audit=pin("audit") if proved else None,
            proofFiles=files,actualInputs=key(q["imports"]),charge=pin("cost"))
    issue=None if proved or blocked else (z.issues[old["record"]] if old else pin("site"))
    return sealed(dict(request=key(q),authority=pin("auth"),validator=spec["reader"],diagnostics=pin("diag"),
                immutable=q["immutable"],script=spec["script"],contract=q["contract"],original=z.original(),
                state=state,execution=step,issue=issue,failure=None if proved else pin("failure"),
                sealedNs=event_time+3,utcSealedNs=event_time+10003,again=old.get("again",False) if old else again))


def finish(z):
    payload=z.packet()
    name=payload["name"]
    row=dict(**prior.clock(z.tail[0]),command=key(z.jobs[name]),stdin=c.digest(wire(payload)),stderr=c.digest(b""),
             stdout=c.digest(wire(a.attest(name,payload))),exit=0)
    return z.check(row,f.stamp(z.receipt(row)))


def assist(z,deliver=True):
    for n in a.REPAIR:
        open_next(z)
        for label in z.tasks[n]:
            if n==s.LIBS[0] and label=="body.operation.f0":
                for i in (1,2):
                    edit=diagnose(z,i)
                    z.submit(attempt(z,edit,again=i==1),edit)
            else:
                z.submit(attempt(z))
        finish(z)
    if not deliver:
        return z
    z.delivery(sealed(dict(**{k:z.release[k] for k in ("revision","tree","review")},release=key(z.release),
                    assisted=z.head,decision=key("decision"),opening=key("start"),isolation=key("separate"),
                    afterNs=z.tail[0]+1,utcAfterNs=z.tail[1]+1)))
    return z


def stack(z,folder="new"):
    open_next(z)
    report,review=public(z.public["revision"],z.automatic,folder,bool(z.base["failures"]))
    child=sealed(dict(**prior.clock(z.tail[0]),review=review.pin,report=key(report),opening=key(z.header),
                      exit=1 if z.base["failures"] else 0,authority=key("child")))
    z.stack(report,review,child)
    finish(z)
    return z


def reach_miss(z):
    open_next(z)
    while z.task()["target"]!="body.operation.f0":
        z.submit(attempt(z))
    return z


class Test(unittest.TestCase):
    def test_decision(self):
        self.assertRaises(ValueError,setup().decision)
        z=assist(setup(),False)
        state=z.decision()
        self.assertEqual(list(state["jobs"]),a.ORDER[:4])
        self.assertEqual(state["head"],f.stamp(state["jobs"][a.ORDER[3]]["receipt"])["sha256"])
        state["jobs"].clear()
        self.assertEqual(len(z.decision()["jobs"]),4)
        self.assertRaises(ValueError,assist(setup()).decision)

    def test_full(self):
        z=stack(assist(setup(True)))
        for name in a.ORDER[5:]:
            open_next(z)
            for _ in z.expected:
                z.submit(attempt(z))
            finish(z)
        result=z.summary()
        self.assertTrue(result["completeAfterAssistance"] and result["allReproduced"])
        self.assertFalse(result["acceptance"])
        self.assertTrue(result["failures"])
        self.assertEqual(len(result["assessed"]),17)
        self.assertEqual(len(a.chain(z.slots)),16)
        self.assertEqual(len({key(job["argv"]) for job in z.jobs.values()}),17)
        self.assertEqual(result["public"]["disposition"],"failed")
        self.assertEqual(result["assessed"]["confirm-stack"]["unresolved"],["finite-open"])
        self.assertEqual(len(result["denominators"]),8)
        for n in a.REPAIR:
            self.assertEqual(result["assessed"]["assist-"+n]["original"],
                             result["assessed"]["confirm-assist-"+n]["original"])
        row="assist-"+s.LIBS[0]
        fixes=[e for e in z.jobsDone[row]["events"] if e["delta"]]
        self.assertEqual([e["classUsed"] for e in fixes],["interactive","interactive"])
        self.assertEqual(len(z.jobsDone[row]["receipt"]["controls"]),2)
        exposed=z.jobsDone["confirm-assist-"+s.CLIENT]["interactive"]
        self.assertIn("combined.link",exposed)
        self.assertNotIn("combined.client",exposed)
        self.assertTrue(result["assessed"]["confirm-"+s.CLIENT]["unresolved"])
        self.assertFalse(result["assessed"]["confirm-assist-"+s.CLIENT]["unresolved"])

    def test_assistance(self):
        z=reach_miss(setup())
        edit=diagnose(z)
        for bad in [dict(record=key("unrelated")),dict(startNs=1),dict(diagnostic=key("other")),dict(stage="link"),
                    dict(delta=dict(edit.payload["delta"],script=key("unpriced"))),
                    dict(delta=dict(edit.payload["delta"],claim=key("weaker"))),
                    dict(delta=dict(edit.payload["delta"],extra=[["contract",key("answer")]]))]:
            with self.assertRaises(ValueError):
                z.task(sealed(dict(edit.payload,**bad)))
        self.assertRaises(ValueError,z.submit,attempt(z,edit))
        self.assertRaises(ValueError,z.packet)
        self.assertRaises(ValueError,a.amend,z.tasks[s.CLIENT]["combined.client"],edit.payload["delta"],s.CLIENT)

    def test_spoofs(self):
        z=setup()
        self.assertRaises(ValueError,deepcopy(z).open,z.jobs[a.ORDER[0]],1,20000,key("w"))
        self.assertRaises(ValueError,deepcopy(z).delivery,sealed({}))
        for key_,value in [("charge",None),("proofFiles",key("edited")),("attempts",2),("replay","wrong"),("classUsed","interactive"),
                           ("actualInputs",key("old")),("visibility",key("private")),("stage","budget")]:
            copy=deepcopy(z)
            open_next(copy)
            e=attempt(copy).payload
            e["execution"][key_]=value
            with self.assertRaises(ValueError):
                copy.submit(sealed(e))

    def test_files(self):
        z=reach_miss(setup())
        edit=diagnose(z)
        for file,reason in [("Other.lean","unlisted helper"),("Common.lean","one replaced proof"),
                            ("../Answer.lean","nonlocal")]:
            after={**edit.payload["delta"]["after"],file:key(file)}
            forged=dict(edit.payload["delta"],after=after,proofFiles=key(after))
            with self.assertRaisesRegex(ValueError,reason):
                z.task(sealed(dict(edit.payload,delta=forged)))
        with self.assertRaisesRegex(ValueError,"unpriced"):
            z.task(sealed(dict(edit.payload,delta=dict(edit.payload["delta"],priced={}))))

    def test_specific_negatives(self):
        z=setup()
        for name,value,reason in (("contract",key("weaker"),"changed contract"),("original",{},"assisted as first"),
                                  ("script",key("alter"),"script or scope")):
            trial=deepcopy(z)
            open_next(trial)
            data=attempt(trial).payload
            data[name]=value
            with self.assertRaisesRegex(ValueError,reason):
                trial.submit(sealed(data))
            with self.assertRaisesRegex(ValueError,"invalidated session"):
                trial.submit(sealed(data))
        trial=reach_miss(deepcopy(z))
        change=diagnose(trial)
        test_spec=trial.tasks[s.CLIENT]["combined.client"]
        with self.assertRaisesRegex(ValueError,"presealed client"):
            a.amend(test_spec,dict(change.payload["delta"],base=key(test_spec)),s.CLIENT)
        with self.assertRaisesRegex(ValueError,"unexplained reversal"):
            trial.submit(attempt(trial))

    def test_confirm(self):
        z=assist(setup())
        self.assertRaises(ValueError,stack,deepcopy(z),"original")
        stack(z)
        reach_miss(z)
        self.assertRaises(ValueError,z.task,diagnose(z))
        e=attempt(z).payload
        e["issue"]=key("unrelated failure")
        self.assertRaises(ValueError,z.submit,sealed(e))
        self.assertRaises(ValueError,z.summary)


if __name__=="__main__":
    unittest.main()
