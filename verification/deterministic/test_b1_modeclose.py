"""Inert fabricated rosters, paths, and logs only. There is no process or random input."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace as NS
import unittest
from unittest.mock import patch

import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))

import b1_modeclose as z


def files(path,obj):
    path.write_text(json.dumps(obj)+"\n")


def transcript(*rows):
    return "".join(json.dumps(r)+"\n" for r in rows)


class Test(unittest.TestCase):
    def setUp(self):
        tmp=TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root=self.root=Path(tmp.name)
        self.sdk=root/"sdk"
        self.sdk.mkdir()
        for name in ("Init","Lean","Other"):
            (self.sdk/(name+".olean")).write_bytes(name.encode())
        self.index=dict(paths=[str(self.sdk)],files={str(f):z.digest(f) for f in self.sdk.iterdir()})
        self.m=NS(LIMIT=240,RSS=32,LEAN="lean",LAKE="lake",CHAIN=[self.sdk],SEP=":",SEARCH=str(self.sdk),
                  PREFIX=root,SCHEMA="fixture",sources=lambda _:None,seal=lambda *a:None)
        self.src,self.pin=dict(commit="B",tree="T"),"a"*64
        self.units={}
        for n in ("Call","Audit"):
            f=root/z.module_file(n)
            f.write_bytes(n.encode())
            self.units[n]=dict(path=str(f),sha256=z.digest(f),source="s",imports=["Init"] if n=="Call"
                                else ["Call","Init"],constants=1 if n=="Call" else 0)
        self.case=dict(name="first",part="fixed",index=0,point="A",family="reference",units=self.units,
                       outside=["Init"],claims=dict(Call=["N.target"]))

    def test_domains(self):
        cases=[self.case,dict(self.case,name="second",part="boundaries",outside=["Init","Other"]),
               dict(self.case,name="second",part="fresh",point="B")]
        left,right=[z.representative(cases,k) for k in ("fixed","additional")]
        self.assertEqual(left["cases"],2)
        self.assertEqual(right["cases"],1)
        self.assertEqual(left["union"],["Init","Other"])
        self.assertFalse(set(left["members"]) & set(right["members"]))
        with self.assertRaises(ValueError):
            z.representative([dict(self.case,outside=["Call"])],"fixed")
        with self.assertRaises(ValueError):
            z.representative(cases[:2],"additional")
        self.assertEqual(z.target("Audit",self.units),self.units)
        broken=deepcopy(self.units)
        broken["Call"]["imports"]=["Audit"]
        with self.assertRaises(ValueError):
            z.target("Audit",broken)

    def test_scope(self):
        base=self.root/"owner"
        base.mkdir()
        path=base/"receipt.json"
        files(path,dict(command="job",review=self.pin,exit=0))
        (base/"Call.olean").write_bytes(b"Owner")
        (base/"Call.lean").write_bytes(b"source")
        unit=dict(path="Call.olean",source="Call.lean",project=False,sourceSha256=z.digest(base/"Call.lean"),
                  sha256=z.digest(base/"Call.olean"),imports=["Init"],constants=1)
        stamp=dict(startNs=5,endNs=9,command="job",sha256=z.digest(path),exit=0)
        owner=dict(id="public",output="owner",stamp=stamp,objects=dict(Call=unit))
        req=dict(id="public",output="owner",command="job",root="Call",declarations=["N.target"])
        roster=dict(schema=z.SCHEMA+"/scope",revision="B",tree="T",review=self.pin,modes=dict(first=[]),required=[req])
        cases=[self.case,dict(self.case,point="B",part="fresh")]
        args=self.root,self.src,self.pin,10,dict(first={}),cases
        groups=z.distinct(*args,roster,[owner])
        self.assertEqual([g["root"] for g in groups],["Audit","Call"])
        self.assertEqual(len(groups[0]["origins"]),2)
        with self.assertRaises(ValueError):
            z.distinct(*args,roster,[])
        with self.assertRaises(ValueError):
            z.distinct(*args,dict(roster,required=[]),[])
        for change in [dict(command="other"),dict(exit=1),dict(endNs=11)]:
            with self.assertRaises(ValueError):
                z.distinct(*args,roster,[dict(owner,stamp=dict(stamp,**change))])
        (base/"Call.lean").write_text("drift")
        with self.assertRaises(ValueError):
            z.distinct(*args,roster,[owner])

    def logs(self,entry,work):
        local=dict(entry["units"])
        lines=[self.m.SEARCH+"\n",f"Lean\t{self.sdk}/Lean.olean\n"]
        if entry["source"] is not None:
            lines.append("")
            local[entry["root"]]=dict(imports=entry["targets"],constants=0)
        direct="".join(f"{n}\t{work}/{n}.olean\t{v['constants']}\t{' '.join(v['imports'])}\n"
                       for n,v in sorted(local.items()))
        loaded=f"Init\t{self.sdk}/Init.olean\n"+"".join(f"{n}\t{work}/{n}.olean\n" for n in local)
        ledger=transcript(["module","Init",[]],["module","Call",["Init","Init"]],
                          ["slot","Call",0,"N.target","Call","theorem"],["module","Audit",["Init","Call"]])
        if entry["source"] is not None:
            ledger+=transcript(["module",entry["root"],entry["targets"]])
        return lines+[direct,loaded,ledger,"replaying "+entry["root"]+" with --fresh\n"]

    def test_fresh(self):
        item=dict(root="Audit",units=self.units,claims=["N.target"],source=None)
        args=self.m,self.root,self.index,[item]
        logs=self.logs(item,self.root/"unit-0000")
        self.assertEqual(z.verify(*args,logs)[0]["slots"],1)
        for i,change in [(0,""),(1,""),(2,logs[2].replace("\t1\t","\t0\t")),(3,logs[3].replace("Call.olean","Foo.olean")),
                         (4,logs[4].replace("target","other")),(4,logs[4].replace("theorem","axiom")),
                         (4,logs[4].replace('["Init", "Call"]','["Init"]')),(5,"replaying Audit\n")]:
            with self.subTest(i=i),self.assertRaises(ValueError):
                z.verify(*args,logs[:i]+[change]+logs[i+1:])
        extra=transcript(["slot","Init",0,"N.target","Call","theorem"])
        with self.assertRaisesRegex(ValueError,"aliased claim"):
            z.verify(*args,logs[:4]+[logs[4]+extra]+logs[5:])
        with self.assertRaises(ValueError):
            z.verify(*args,logs+[logs[-1]])

    def test_build(self):
        item=z.representative([self.case],"fixed")
        actions=[item]
        job=dict(argv=["lake","path"],env={},output=z.AGGREGATE,keys=[z.AGGREGATE])
        out=self.root/job["output"]
        (out/"tmp").mkdir(parents=True)
        work=out/"unit-0000"
        work.mkdir()
        listing=z.plan(self.m,out,job,actions)
        logs=self.logs(item,work)
        for rel,req in listing["material"].items():
            (out/rel).write_bytes(req["text"].encode() if "text" in req else Path(req["copy"]).read_bytes())
        (work/z.module_file(item["root"])).write_bytes(b"new")
        records=[]
        for i,(s,text) in enumerate(zip(listing["commands"],logs,strict=True)):
            (out/s["log"]).write_text(text)
            (out/s["stderr"]).write_bytes(b"")
            records.append(dict(**s,startNs=i+2,endNs=i+3,exit=0,peakKiB=1,userUs=0,systemUs=1,
                                sha256=z.digest(out/s["log"])))
        put=lambda rows:files(out/"commands.json",rows)
        put(records)
        args=out,listing,actions,1,20
        self.assertEqual(z.inspect(*args)[2],logs)
        self.assertEqual(z.verify(self.m,out,self.index,actions,logs)[0]["aliases"],{})
        scope=self.m,z.AGGREGATE,actions,{},None,{},self.index
        with patch.object(z,"scope",return_value=scope),patch.object(z,"compiler_inputs",return_value=self.index):
            ctx={"sdk":z.key(self.index)}
            receipt=z.supervisor(self.root,self.src,job,self.pin,ctx,1,20,None)
            files(out/"receipt.json",receipt)
            stamp=dict(command=z.key(job),startNs=1,endNs=20,exit=0,sha256=z.digest(out/"receipt.json"))
            result=z.check(self.root,self.src,job,self.pin,stamp,ctx,None)
            self.assertFalse(result["acceptance"])
            self.assertEqual(result["newBodyCredits"],0)
        for change in [dict(exit=1),dict(peakKiB=0),dict(argv=["echo"]),dict(startNs=1)]:
            put([*records[:-1],dict(records[-1],**change)])
            with self.assertRaises(ValueError):
                z.inspect(*args)
        put(records)
        (work/"Audit.olean").write_bytes(b"other")
        with self.assertRaises(ValueError):
            z.inspect(*args)

    def test_disclosure(self):
        fixed={"p":dict(receipt="p",endNs=8)}
        req={"after":10}
        grant=dict(schema=z.SCHEMA+"/grant",issued=11,request=z.key(req),values={"p":"opaque"})
        seen=[]
        self.m.opening=lambda frozen,opened,mode,before:seen.append((mode,before["sha256"]))
        self.assertEqual(z.opened(self.m,{},fixed,req,grant,15)["endNs"],15)
        self.assertEqual(seen,[("p","p")])
        for change in [dict(issued=10),dict(issued=False),dict(issued=15),dict(request="other")]:
            with self.assertRaises(ValueError):
                z.opened(self.m,{},fixed,req,dict(grant,**change),15)

    def test_opening_request(self):
        out=self.root/z.OPEN
        (out/"tmp").mkdir(parents=True)
        job=dict(keys=[z.OPEN],output=z.OPEN,argv=["lake","path"],env={})
        args=self.root,self.src,job,self.pin,{}
        fixed=dict(a={"endNs":7,"receipt":"closed"})
        self.m.opening=lambda *args:None
        with patch.object(z,"scope",return_value=(self.m,z.OPEN,[],{},fixed,{},None)):
            recipe=z.dispatch(*args,10)
            step,=recipe["commands"]
            files(out/"commands.json",[dict(**step,startNs=11,endNs=12,exit=0,userUs=1,
                                             systemUs=1,peakKiB=1024,sha256=z.c.digest((self.m.SEARCH+"\n").encode()))])
            (out/step["log"]).write_text(self.m.SEARCH+"\n")
            (out/step["stderr"]).write_text("")
            req=z.request(*args,10,13)
            grant=dict(schema=z.SCHEMA+"/grant",request=z.key(req),issued=15,values={"a":"opaque"})
            receipt=z.supervisor(*args,10,20,grant)
            files(out/"receipt.json",receipt)
            stamp=dict(command=z.key(job),exit=0,startNs=10,endNs=20,sha256=z.digest(out/"receipt.json"))
            self.assertEqual(z.check(*args[:4],stamp,{},grant)["result"]["opened"]["fixed"],fixed)
            with self.assertRaises(ValueError):
                z.check(*args[:4],stamp,{},dict(grant,issued=10))
            with self.assertRaises(ValueError):
                z.check(*args[:4],stamp,{},dict(grant,values={"a":"other"}))

    def test_prefix(self):
        self.m.jobs=lambda *a:{}
        self.m.PARTS=["boundaries","fixed","fixed-check","fresh","fresh-check"]
        self.m.PROFILES={"m":NS(EDGES=[0])}
        self.m.work=lambda root,n,part:root/part
        self.m.stable=lambda *a:None
        history=[]
        for i,part in enumerate(self.m.PARTS):
            count=6 if i else 1
            row=dict(part=part,samples=list(range(count)))
            if not i%2:
                report=self.root/part/"replay"/"summary.json"
                report.parent.mkdir(parents=True)
                files(report,dict(module_count=count,case_imports=["A"],rows=row["samples"]))
                row["checked"]=dict(path=str(report.parent),summary=z.digest(report),cases=count,arguments=count,imports=["A"])
            history.append(row)
        self.m.validate=lambda *args:history[:args[-1]+1]
        stages=[dict(startNs=2*i+2,endNs=2*i+3,sha256=str(i)) for i in range(5)]
        args=self.m,self.root,self.src,self.pin,{"m":{}},{"endNs":1}
        with patch.object(z,"case",return_value={}):
            fixed,isolated,cases=z.prefix(*args,None,{"m":stages[:3]},15)
            self.assertEqual((len(isolated),len(cases)),(2,7))
            self.assertEqual(fixed,{"m":{"receipt":"2","endNs":7}})
            fixed,isolated,cases=z.prefix(*args,{},{"m":stages},15)
            self.assertEqual((len(isolated),len(cases)),(3,13))
            for change in [dict(sha256="1"),dict(startNs=4),dict(endNs=16)]:
                with self.assertRaises(ValueError):
                    z.prefix(*args,{},{"m":[*stages[:4],dict(stages[4],**change)]},15)

    def test_partial(self):
        self.m.jobs=lambda *a:{}
        with self.assertRaisesRegex(ValueError,"all owners"):
            z.prefix(self.m,self.root,self.src,self.pin,{"same":{}},{},None,{"same":[]},10)


if __name__=="__main__":
    unittest.main()
