"""No launches, project profiles, earlier evaluations or generator inputs. All data below are synthetic."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace as NS
import unittest
from unittest.mock import patch

import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))

import b1_modegate as g


def encode(obj):
    return json.dumps(obj,sort_keys=True)+"\n"


def put(path,obj):
    path.write_text(encode(obj))


def standalone(d):
    def coordinates(t,q,part,opaque):
        assert part=="boundaries" and opaque is None
        for label,verb,args in (("check","check",[]),("diversity","draw",[]),("shrink","shrink",q.SHRINK)):
            reg=t.directory(t.folder/("regressions-"+label))
            fields = dict(EPHYRA_REGRESSIONS_DIR=str(reg))
            if label!="shrink":
                fields.update(EPHYRA_SEED="synthetic",EPHYRA_TESTS="4096" if label=="check" else "32")
            output=t.run(label,[d/"generator",verb,q.FAMILY,*args],env={**t.job["env"],**fields})
            if verb=="check":
                g.same(output,"","self-test")
        return [("edge-0",(0,0,0))]

    def draws(text,n,q):
        values=json.loads(text)
        g.need(values and (n is None or len(values)==n),"draw count")
        return values

    def profile(name):
        return NS(MODE=name,FAMILY="example",SHRINK=(0,2,0),EDGES=[(0,0,0)],CONFIG={"key":name},CHECKS=["fault"],
                  SEED="synthetic",SDK=["Test"],domain=lambda v:v,ORDER={"Program":[],"Law":[]},
                  generate=lambda x:("case",str(x),{"Law":"law"}),oracle=lambda x:dict(allowed=[0]))

    profiles = {f"p{i}":profile(f"p{i}") for i in range(16)}
    catalog = {n:dict(registration=q.CONFIG,kind="proof") for n,q in profiles.items()}
    env = lambda out:dict(TMPDIR=str(out/"tmp"))
    return NS(PROFILES=profiles,catalog=lambda _:catalog,sources=lambda _:None,
              LIMIT=240,RSS=32,GEN=d/"generator",LAKE=d/"lake",SCHEMA="synthetic",SEARCH="tools",
              coordinates=coordinates,parse_draw=draws,environment=env,seal=lambda s,r,row:row["endNs"])


class Test(unittest.TestCase):
    def setUp(self):
        tmp=TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root=Path(tmp.name)
        self.src,self.pin,self.build=dict(commit="a",tree="b"),"a"*64,"b"*64
        self.m=standalone(self.root)
        self.matrix={"modes":dict.fromkeys(self.m.PROFILES,"proof")}
        self.ctx=dict(build={})
        self.m.GEN.write_text("synthetic")
        self.sdk = dict(modules=dict(Test="module"),tools={str(self.m.GEN):dict(
            path=str(self.m.GEN),sha256=g.digest(self.m.GEN))})
        self.m.prepared=lambda:deepcopy(self.sdk)
        for obj,name,ret in ((g,"public",(self.m,self.matrix)),(g,"current",self.build),
                             (g.p,"steps",[dict(env={})]),(g.b,"reservation",{})):
            helper=patch.object(obj,name,return_value=ret)
            helper.start()
            self.addCleanup(helper.stop)
        self.reserved={n:g.reservation(self.src,self.matrix,n) for n in g.KEYS}
        self.reserved[g.b.KEY]={}
        self.controls,self.freeze=g.jobs(self.root,self.src,self.reserved)
        self.cargo=dict(reason="compiler-artifact",fresh=False,filenames=[str(self.m.GEN)],
            executable=str(self.m.GEN),manifest_path=str(g.ROOT/"fuzz/Cargo.toml"),profile={"test":False},
            target=dict(name="proofs",kind=["example"],src_path=str(g.ROOT/"fuzz/examples/proofs.rs")))
        self.finished=dict(reason="build-finished",success=True)
        self.stream={"build":encode(self.cargo)+encode(self.finished),"check":"","search":"tools\n",
                     "diversity":encode([[0,i,1] for i in range(32)]),"shrink":encode([[0,1,0]])}

    def stage(self,job,context,start):
        args = self.root,self.src,job,self.pin
        out = self.root/job["output"]
        (out/"tmp").mkdir(parents=True)
        steps=g.dispatch(*args,context,start)
        self.assertEqual(len(steps),1)
        rows=[]
        for i,s in enumerate(steps):
            if "EPHYRA_REGRESSIONS_DIR" in s["env"]:
                Path(s["env"]["EPHYRA_REGRESSIONS_DIR"]).mkdir()
            (out/s["log"]).write_text(self.stream[s["label"].split("-")[-1]])
            (out/s["stderr"]).write_bytes(b"")
            row=dict(**s,startNs=start+i+1,endNs=start+i+2,exit=0,peakKiB=10,userUs=1,systemUs=2,
                     sha256=g.digest(out/s["log"]))
            if s["label"]=="build":
                allow,more=g.after_build(*args,context,start,row)
                put(out/"admission.json",allow)
                steps.extend(more)
            rows.append(row)
        put(out/"commands.json",rows)
        end=start+len(rows)+3
        receipt=g.supervisor(*args,context,start,end)
        put(out/"receipt.json",receipt)
        stamp=dict(command=g.key(job),startNs=start,endNs=end,exit=0,sha256=g.digest(out/"receipt.json"))
        return stamp,g.check(*args,stamp,context)

    def test_full(self):
        stamp,controls=self.stage(self.controls,self.ctx,1)
        self.assertEqual(len(controls["costs"]["intervals"]),49)
        authority=dict(schema=g.SCHEMA+"/exclusions",review=self.pin,revision="a",values=[1,4],endNs=30)
        context=dict(**self.ctx,previous=stamp,authority=authority)
        seal,view=self.stage(self.freeze,context,70)
        frozen=view["result"]["frozen"]
        self.assertEqual(frozen["generatorControls"],stamp["sha256"])
        self.assertEqual(frozen["toolchain"],controls["prepared"])
        self.assertIs(view["acceptance"],False)
        self.assertEqual(view["newBodyCredits"],0)
        for bad in [dict(context,previous=dict(stamp,endNs=71)),dict(context,authority=dict(authority,endNs=71)),
                    dict(context,authority=dict(authority,values=[1,3])),dict(context,authority=dict(authority,values=[2,2]))]:
            with self.assertRaises(ValueError):
                g.check(self.root,self.src,self.freeze,self.pin,seal,bad)
        self.m.GEN.write_text("replaced")
        with self.assertRaises(ValueError):
            g.check(self.root,self.src,self.freeze,self.pin,seal,context)

    def test_drift(self):
        stamp,_=self.stage(self.controls,self.ctx,1)
        out=self.root/g.CONTROL
        raw=json.loads((out/"commands.json").read_text())
        def rejects():
            with self.assertRaises(ValueError):
                g.check(self.root,self.src,self.controls,self.pin,stamp,self.ctx)
        for change in [dict(exit=1),dict(startNs=1),dict(label="drift"),dict(peakKiB=0),dict(argv=[])]:
            put(out/"commands.json",[raw[0],dict(raw[1],**change),*raw[2:]])
            rejects()
        put(out/"commands.json",raw)
        (out/"004.stderr").write_text("unexpected")
        rejects()
        (out/"004.stderr").write_text("")
        put(out/"admission.json",{})
        rejects()

    def test_hole(self):
        self.m.catalog({})["p3"]["registration"]=None
        self.assertEqual(len(g.jobs(self.root,self.src,self.reserved)),2)
        with self.assertRaisesRegex(ValueError,"unregistered modes"):
            g.dispatch(self.root,self.src,self.controls,self.pin,self.ctx,1)

    def test_build(self):
        for row in [dict(self.cargo,executable="other"),dict(self.cargo,reason="compiler-message"),
                    dict(self.cargo,profile=dict(test=True))]:
            with self.assertRaises(ValueError):
                g.cargo(encode(row)+encode(self.finished),self.m.GEN)

    def test_wrong_profile(self):
        steps=g.commands(self.m,self.root,g.CONTROL,self.m.catalog({}))[1:4]
        for k,s in [("check","warn"),("diversity",encode([[0,1,1]]*32)),("shrink",encode([[0,3,0]]))]:
            text={**self.stream,k:s}
            with self.assertRaises(ValueError):
                g.validate_mode(self.m,self.root/g.CONTROL,self.m.PROFILES["p0"],steps,
                    [text[k] for k in ("check","diversity","shrink")])


if __name__=="__main__":
    unittest.main()
