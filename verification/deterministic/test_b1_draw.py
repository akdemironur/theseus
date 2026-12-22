"""Invented metadata only. All catalog, script and source reads replaced in memory."""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch


def no_process(event, args):
    if event in {"subprocess.Popen","os.system","os.fork","os.spawn","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(no_process)
sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_draw as d
from b1_draw import key, s


def hashes(tag,fields):
    return {k:key([tag,k]) for k in fields.split()}


def fake_public():
    rows={"infer":{"applications":["public"]},"providers":{"input":"one"},
          "combined-transfer":{"input":"two"},"loop-transfer":{"input":"three"}}
    return rows,dict(cases=[["comparison"]],historical_rows={},generated=dict(rows=1,sources=1)),{"public"}


class Fixture:
    def __init__(self,root):
        self.root=root
        self.src=dict(commit="a"*40,tree="b"*40)
        revision=dict(self.src,sourceSha256=key("source"),planSha256=key("plan"))
        self.review=key("review")
        self.policy=p=dict(schema="theseus.transfer.selection/1",matrix=s.MATRIX,panel=s.PANEL,script=s.SCRIPT,
                       lock=hashes("lock",s.LOCK),contracts={n:key(n) for n in s.LIBS[:2]},
                       actors=dict(selector="sel",client="cli",verifier="ver",team=["sel","cli","ver"]),
                       families=["alpha","beta"], pool={n:dict(external=[] if i==6 else
                       [key(["origin",n,j]) for j in range(2)],fallback=key(["fallback",n])) for i,n in enumerate(s.SLOTS)},
                       exclusions={k:[dict(key=k.lower(),family=k.lower(),fingerprints=hashes(k,s.PRINTS))] for k in s.POPS.split()})
        self.seals=seals={}
        events=[]
        for i,stage in enumerate(d.SEALS):
            pin=key(["seal",i])
            verdict=seals[stage]=dict(stage=stage,review=self.review,revision=revision,transferCredit=0,
                                      acceptance=False,clock=dict(startNs=1+2*i,endNs=2+2*i,utcStartNs=1+2*i,utcEndNs=2+2*i),
                                      before=dict(sha256=pin))
            if i==0:
                verdict["document"]=dict(lock=p["lock"])
            else:
                kind,data=[("contracts",p["contracts"]),("script",d.script(p)),("publication",key(p))][i-1]
                event=dict(kind=kind,previous=key(events[-1]) if events else key(p),evidence=pin,data=data)
                events.append(event)
                verdict["event"]=event
                if i==3:
                    verdict["publication"]=key(event)
        self.prefix=dict(policy=p,events=events)
        self.job=job=dict(keys=["selection"],output="selection",condition=None,policy=key("reservation"),
                         revision=self.src["commit"],lane="serial",argv=["example"],env={})
        score=dict(kind="public-score",previous=key(events[-1]),evidence=key("first"),
                   data=dict(engine=p["lock"]["engine"],stack="miss"))
        self.binding=b=dict(schema=d.gate.SCHEMA,status="public-prerequisite",review=self.review,
                       observation=key("score"),event=score,selectionCommand=key(job),head=key("head"),
                       afterNs=10,utcAfterNs=11,acceptance=False,inputClass=None,transferCredit=0)
        self.header=dict(command=key(job),review=self.review,startNs=12,utcStartNs=12,
                         previous=key(score),prerequisite=key(b))

    def begin(self):
        return d.Session(self.src,self.job,self.binding,self.seals,self.prefix,self.header)

    def response(self, q):
        k=q["kind"]
        if k in ("select","reject","retain"):
            return q["expected"]
        slot=q["slot"]
        if k in ("inspect","author"):
            i=s.SLOTS.index(slot)
            actor="sel" if k=="author" else "origin"
            name=f"item-{i}-{q['ordinal']}"
            return dict(slot=slot,ordinal=q["ordinal"],origin=q["origin"],id=name,
                        family=f"provider-{i}" if i<3 else self.policy["families"][(i-3)//2],
                        author=actor,selfAuthored=k=="author",fingerprints=hashes(name,s.PRINTS),contract=key(slot),
                        oracle=key(["oracle",name]),oracleAuthor="independent",specAuthor="model",review=key(["review",name]),
                        checks={n:True for n in s.CHECKS.split()})
        if k=="instantiate":
            return dict(**q["expected"],id="client",fingerprints=hashes("client",s.PRINTS),
                        oracle=key("oracle"),oracleAuthor="judge")
        if slot in s.LIBS:
            extra=hashes(slot,"header consumer caller boundaryCaller")
        elif slot in s.LOOPS:
            extra=dict(laws=key(["laws",slot]),author="math",auditor="auditor",audit=key(["checked",slot]),
                       noInvariant=True,noTransition=True)
        else:
            extra=d.script(self.policy)
        return dict(**q["expected"],frozen=hashes(slot,s.INPUTS),extra=extra)

    def packet(self, session):
        q=session.request()
        n=13+2*q["index"]
        return dict(request=q,data=self.response(q),proof=key(["observed",q["index"]]),
                    startNs=n,endNs=n+1,utcStartNs=n,utcEndNs=n+1,userUs=2,systemUs=1,peakKiB=10)

    def feed(self,session,packet=None):
        packet=packet or self.packet(session)
        session.submit(packet,key(packet))

    def complete(self,session=None,stop=None):
        session=session or self.begin()
        while session.state=="active" and session.request()["kind"]!=stop:
            self.feed(session)
        return session

    def inputs(self,session):
        authority=d.Authority(self.header,[key(x) for x in session.packets],session.expected_bindings(),
                              key(session.doc["events"][-1]))
        finish=dict(startNs=500,endNs=501,utcStartNs=600,utcEndNs=601,userUs=5,systemUs=2,peakKiB=20)
        return authority,finish

    def archive(self,session):
        auth,finish=self.inputs(session)
        folder=self.root/d.OWNER
        folder.mkdir()
        files=d.material(session,auth,finish,self.review)
        for name,raw in files.items():
            (folder/name).write_bytes(raw)
        stamp=dict(command=key(self.job),startNs=self.header["startNs"],endNs=finish["endNs"],
                   sha256=d.c.digest(files["receipt.json"]),exit=0)
        return auth,stamp

    def verify(self,auth,before):
        with patch.object(d,"jobs",return_value=[self.job]):
            return d.check(self.root,self.src,self.job,self.binding,self.seals,self.prefix,before,auth)


class Selection(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(s,"check_script",return_value=None))
        self.enterContext(patch.object(s,"public",side_effect=fake_public))
        tmp=self.enterContext(TemporaryDirectory())
        self.f=Fixture(Path(tmp).resolve())

    def test_nominal(self):
        f=self.f
        session=f.complete()
        self.assertEqual(session.state,"retained")
        auth,stamp=f.archive(session)
        result=f.verify(auth,stamp)
        self.assertEqual(result["status"],"checked-selection")
        self.assertEqual(result["stack"],"miss")
        self.assertEqual(result["steps"],24)
        self.assertEqual(list(result["denominator"]),s.ROSTER)
        self.assertEqual(result["transferCredit"],0)
        self.assertEqual(result["selfAuthored"],["item-6-0","client"])
        self.assertEqual(result["costs"]["childrenNs"],25)
        self.assertFalse(result["acceptance"])
        self.assertEqual([x["request"]["slot"] for x in session.packets if x["request"]["kind"]=="inputs"],s.ROSTER)
        role=s.LIBS[0]
        a=auth.approved[role]
        d.verify_role(result,role,**a)
        h=dict(review=f.review,command=key("child"),startNs=501,utcStartNs=601,prerequisite=key(result),
               previous=result["journal"],slot=role,candidate=key(a["candidate"]),inputs=key(a["inputs"]))
        d.require_dependency(result,h,role)
        for field,bad in [("previous",key("changed")),("inputs",key("other")),("startNs",500),("utcStartNs",600)]:
            with self.assertRaises(ValueError):
                d.require_dependency(result,dict(h,**{field:bad}),role)
        with self.assertRaises(ValueError):
            d.verify_role(result,role,a["candidate"],dict(a["inputs"],extra={}))
        with self.assertRaises(ValueError):
            f.feed(session)

    def test_precondition(self):
        for change in (dict(startNs=9),dict(utcStartNs=10),dict(previous=key("later")),
                       dict(prerequisite=key("changed")),dict(command=key("different"))):
            f=Fixture(self.f.root)
            f.header.update(change)
            with self.assertRaises(ValueError):
                f.begin()
        f=self.f
        f.seals[d.ENGINE]["revision"]["tree"]="c"*40
        with self.assertRaises(ValueError):
            f.begin()

    def test_ordered(self):
        f=self.f
        s1=f.begin()
        x=f.packet(s1)
        x["data"]["checks"]["domain"]=False
        x["data"]["fingerprints"]["flow"]=f.policy["exclusions"]["generated"][0]["fingerprints"]["flow"]
        f.feed(s1,x)
        self.assertEqual(s1.request()["expected"]["reasons"],["domain","same-flow"])
        f.feed(s1)
        y=f.packet(s1)
        self.assertEqual(y["request"]["ordinal"],1)
        y["data"]["fingerprints"]["source"]=x["data"]["fingerprints"]["source"]
        f.feed(s1,y)
        self.assertEqual(s1.request()["expected"]["reasons"],["same-source"])
        f.feed(s1)
        self.assertEqual(s1.request()["kind"],"author")
        f.feed(s1)
        f.feed(s1)
        self.assertEqual(s1.request()["slot"],s.LIBS[1])
        f.complete(s1)
        self.assertEqual(len(d.close(s1,f.inputs(s1)[0])[0]["result"]["rejected"]),2)

    def test_first_eligible(self):
        f=self.f
        for mutate in (lambda p:p["data"].update(ordinal=1),lambda p:p["data"].update(origin=key("replacement")),
                       lambda p:p["data"].update(selfAuthored=True),lambda p:p["request"].update(kind="author")):
            sess=f.begin()
            x=f.packet(sess)
            mutate(x)
            with self.assertRaises(ValueError):
                f.feed(sess,x)
            with self.assertRaises(ValueError):
                sess.request()
        sess=f.begin()
        f.feed(sess)
        x=f.packet(sess)
        x["data"]=dict(x["data"],reasons=["material"])
        with self.assertRaises(ValueError):
            f.feed(sess,x)

    def test_exhausted(self):
        f=self.f
        sess=f.begin()
        for i in range(3):
            x=f.packet(sess)
            x["data"]["checks"]["material"]=False
            f.feed(sess,x)
            f.feed(sess)
        self.assertEqual(sess.state,"exhausted")
        result=f.verify(*f.archive(sess))
        self.assertEqual(result["status"],"exhausted")
        self.assertFalse(result["slots"])
        self.assertEqual(len(result["rejected"]),3)
        with self.assertRaises(ValueError):
            d.require_dependency(result,{},s.LIBS[0])

    def test_client_and_inputs(self):
        f=self.f
        session=f.complete(stop="instantiate")
        x=f.packet(session)
        x["data"]["providers"].reverse()
        with self.assertRaises(ValueError):
            f.feed(session,x)
        for field,bad in (("candidate",key("other")),("slot",s.CLIENT),("firstClass","assisted")):
            session=f.complete(stop="inputs")
            x=f.packet(session)
            x["data"][field]=bad
            with self.assertRaises(ValueError):
                f.feed(session,x)
        session=f.complete(stop="inputs")
        for _ in s.LIBS:
            f.feed(session)
        x=f.packet(session)
        x["data"]["extra"]["noTransition"]=False
        with self.assertRaises(ValueError):
            f.feed(session,x)

    def test_observations(self):
        f=self.f
        for change in (dict(startNs=1),dict(utcStartNs=0),dict(userUs=True)):
            sess=f.begin()
            with self.assertRaises(ValueError):
                f.feed(sess,dict(f.packet(sess),**change))
        sess=f.begin()
        f.feed(sess)
        with self.assertRaises(ValueError):
            f.feed(sess,dict(f.packet(sess),proof=sess.packets[0]["proof"]))
        sess=f.begin()
        with self.assertRaises(ValueError):
            sess.submit(f.packet(sess),key("other"))

    def test_external_authority(self):
        f=self.f
        auth,stamp=f.archive(f.complete())
        altered=deepcopy(auth.approved)
        altered[s.LIBS[1]]["inputs"]["frozen"]["inputs"]=key("replacement")
        for authority in (replace(auth,steps=auth.steps[:-1]),replace(auth,steps=auth.steps[::-1]),
                          replace(auth,journal=key("other")),replace(auth,approved=altered)):
            with self.assertRaises(ValueError):
                f.verify(authority,stamp)
        path=f.root/d.OWNER/"journal.json"
        path.write_bytes(path.read_bytes()+b" ")
        with self.assertRaises(ValueError):
            f.verify(auth,stamp)

    def test_contract_and_authorship(self):
        f=self.f
        sess=f.begin()
        x=f.packet(sess)
        x["data"].update(id="public",author="sel",selfAuthored=True,oracleAuthor="ver",
                         family="beta",contract=key("wrong-contract"))
        f.feed(sess,x)
        self.assertEqual(sess.request()["expected"]["reasons"],
                         ["known-id","authorship","independence","contract","family"])
        f.feed(sess)
        f.complete(sess)
        self.assertEqual(d.close(sess,f.inputs(sess)[0])[0]["result"]["selfAuthored"][0],"public")

    def test_denominator(self):
        f=self.f
        sess=f.complete(stop="retain")
        with self.assertRaises(ValueError):
            sess.expected_bindings()
        x=f.packet(sess)
        del x["data"][s.CLIENT]
        with self.assertRaises(ValueError):
            f.feed(sess,x)
        sess=f.complete()
        auth,finish=f.inputs(sess)
        with self.assertRaises(ValueError):
            d.close(sess,replace(auth,approved={}))
        with self.assertRaises(ValueError):
            d.receipt(sess,auth,dict(finish,utcStartNs=4),f.review)

    def test_projection(self):
        f=self.f
        matrix=dict(temporary="test")
        with patch.object(d,"__file__",str(d.ROOT/d.SELF)),patch.object(d.c,"policies",return_value=({},matrix,{})), \
             patch.object(d.gate,"raw",return_value=key("bytes")):
            role=dict(lane="serial",revision=f.src["commit"],policy=key([d.OWNER,key(matrix),f.src["commit"]]))
            reserve=dict(keys=[d.OWNER],lane="serial",revision=f.src["commit"],condition=None,policy=key([role]))
            src=dict(f.src,files={k:dict(sha256=key("bytes")) for k in
                     (d.SELF,d.gate.SELF,d.seals_api.SELF,d.c.BASE+"transfer/selection.py",d.c.BASE+"transfer/public_score.py")})
            job,=d.jobs(f.root,src,{d.OWNER:reserve})
            self.assertEqual(job["output"],"selection")
            with self.assertRaises(ValueError):
                d.jobs(f.root,src,{d.OWNER:dict(reserve,lane="other")})


if __name__=="__main__":
    unittest.main()
