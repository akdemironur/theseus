"""No existing scripts, source fixtures, files or processes are used as inputs."""
from io import BytesIO
from pathlib import Path
from types import SimpleNamespace as NS
import re
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import b1_apps as b
sys.path.pop(0)

ROOT=Path("/fiction/apps")
SRC={"commit":"a"*40,"files":{"Theseus/Support.lean":{}}}
PIN="d"*64
HEAD=b"olean\x04\x014.37.1\0"
PREP=dict(commit=SRC["commit"],modules={"Theseus.Support":b.digest(HEAD)},elapsedNs=90,tools={})
REPORTS="proved safe reach result wrong".split()
END=" depends on axioms: [propext, Classical.choice, Quot.sound]\n"
ALL=b.MODULES+["MovedSite"]


def panel():
    out={"unrelated":{"row":"other"}}
    for name,(protocol,lane,arms,controls,replay) in b.PAIRS.items():
        for case in b.CASES:
            for i,arm in enumerate(arms):
                s=dict(row=name,case=case,protocol=protocol,trial=1,order=i,arm=arm,output="first",
                       size=None,history=None,edit=None)
                h=b.key(s)
                out["slot/"+h]=dict(**s,lane=lane,controls=controls,replay=replay,condition=None,slot=h)
    return out


def commands(root,src,slots):
    return [b.bind(root,src,s) for s in b.rows(slots)]


def parent(m):
    return b.encode(dict(part=m,parent="Test."+m+".repaired",site=m,rule="rule"))+b"\n"


def probe(c,cause,first):
    return b.encode(dict(site=c["site"],cause=cause,first=first,refutation=False,
                         residuals=int(first is not None),extraneous=0))


def message(m,blinded):
    c=BOOK.diagnoses[m]
    if blinded:
        return b"".join(probe(c,k,v)+b"\n" for k,v in c["first"])
    return probe(c,"none",None)+b"\n"+("'Theseus.Tests.Diagnostics."+m+".repaired'"+END).encode()


def check(cases,logs):
    for c in cases:
        m=c["module"]
        b.need(logs[m+".log"]==message(m,True)+message(m,False),"joined logs")
    return dict(panelCounts={"sites":11},supplement={"module":"MovedSite"})


BOOK=NS(d=NS(probe=probe,check=check),
        parents=NS(ROOT="Test.",difference=lambda *args:"P"),
        meter=NS(WORD=re.compile(r"\w+|[^\w\s]"),strip_comments=lambda text,_:text),
        diagnoses={m:dict(module=m,site=m,rule="rule",first=[("missing","A"),("no-rule","C")],
                          reports=["repaired"]) for m in ALL})


def build(src,s,a):
    names=["Helper",*b.targets(s)]
    inputs={b.file(n):n.encode() for n in names}
    prices={m:b.priced(NS(meter=a.meter,spans={}),b.file(m),m.encode(),"source",s["case"]) for m in names}
    return NS(s=s,trans={},order=names,inputs=inputs,prices=prices,targets=names[1:])


def endpoint():
    return "".join("'Apps."+x+"'"+END for x in REPORTS).encode()


class Plans(unittest.TestCase):
    def test_slots(self):
        slots=panel()
        ids=b.row_keys(slots)
        self.assertEqual([len(ids),len(set(ids))],[44,44])
        self.assertEqual([slots[k]["arm"] for k in ids[:2]+ids[-2:]],
                         ["explicit","opt-in","blinded","repair"])
        cmds=commands(ROOT,SRC,slots)
        routes={k:dict(output=j["output"],ordinal=0,command=b.key(j),kind="driver",wave=i+1)
                for i,(k,j) in enumerate(zip(ids,cmds))}
        b.routes(slots,cmds,routes)
        routes[ids[25]]["wave"]-=1
        with self.assertRaises(ValueError):
            b.routes(slots,cmds,routes)
        slots[ids[12]]=dict(slots[ids[12]],case="crossed")
        with self.assertRaises(ValueError):
            b.row_keys(slots)

    def test_arms(self):
        for case in b.CASES:
            x,y=[b.route(case,arm) for arm in ("explicit","opt-in")]
            self.assertNotEqual(x.proof,y.proof)
            self.assertEqual((x.result,x.bad),(y.result,y.bad))
            for route in (x,y):
                body=b.claim(route).decode()
                self.assertIn(route.caller,body)
                self.assertIn(route.provider,body)
                self.assertIn("depends on forbidden",body)
                self.assertEqual(body.count("#print axioms"),5)
                self.assertNotRegex(body,"sorry|native_decide|unsafe")
        self.assertIn("proof",b.FINAL.lower())

    def test_blinding(self):
        case={"module":"A"}
        src=("#cpp_probe_vc site : P\n\nsection\n#cpp_probe_vc site : P →\n  Q\nend\n\n"
             "section\n#cpp_probe_vc site : P\ntheorem repaired : P := by cpp_apply_vc\n"
             "end\n#print axioms repaired\nend Theseus.Tests.Diagnostics.A\n").encode()
        cut=b.split_site(case,src,True)
        self.assertNotIn(b"theorem repaired",cut)
        self.assertEqual(len(cut),len(src))
        self.assertEqual(cut.count(b"#cpp_probe_vc"),2)
        repaired=b.split_site(case,src,False)
        self.assertEqual(len(repaired.splitlines()),len(src.splitlines()))
        self.assertEqual(repaired.index(b"theorem repaired"),src.index(b"theorem repaired"))
        self.assertEqual(repaired.count(b"#cpp_probe_vc"),1)
        with self.assertRaises(ValueError):
            b.split_site(case,src.replace(b"Q",b"Q\ntheorem repaired"),True)
        audit="".join(f"import {m}\n" for m in [*ALL,b.SUPPORT])
        audit+="".join("  audit "+chr(96)+m+" 1\n" for m in ALL)
        result=b.parent_source(["AwardSite","MovedSite"],audit.encode())
        self.assertEqual(result.index(b"  audit `MovedSite"),audit.encode().index(b"  audit `MovedSite"))
        self.assertIn(b"MovedSite",result)
        self.assertNotIn(b"QueueSite",result)

    def test_plans(self):
        # Stub only source bytes and fixture data. Exercise the real role selector and command emitter.
        units=[[p,"program",["x.cpp"],[],"0"*64] for p in ["comparison/Program.lean"]+
               ["other/F"+str(n)+".lean" for n in range(17)]]
        book=NS(native={"units":units},spans={},meter=BOOK.meter)
        for slot in b.rows(panel())[:22]:
            roots=b.route(slot["case"],slot["arm"]).imports
            extra=b.LOCAL.get(slot["case"],"").split()
            if slot["case"]=="reverse" and slot["arm"]=="opt-in":
                extra.append("Theseus.Library.IntList.Link")
            def source(src,rel):
                needed=extra if Path(rel).name==Path(b.file(roots[0])).name else []
                return ("import Init\n"+"".join("import "+m+"\n" for m in needed)).encode()
            with patch.object(b,"get",source):
                plan=b.build_plan(SRC,slot,book)
            if slot["case"]=="combined" and slot["arm"]=="opt-in":
                text=plan.inputs[b.file(b.FINAL)].decode()
                self.assertIn("``InvokeCases.CombinedAB.installed,``Combined.Install.specAB]",text)
                self.assertIn("`Combined.Native.clientAB",text)
                self.assertNotRegex(text,r"(?<!`)`Combined\.Install\.specAB")
            self.assertEqual(plan.order[-1],b.FINAL)
            self.assertIn(b.SUPPORT,plan.order)
            job=b.bind(ROOT,SRC,slot)
            stages=list(b.specs(ROOT/job["output"],job,plan))
            self.assertEqual(stages[-1]["argv"][5:],job["argv"])
            self.assertEqual(stages[-2]["name"],"support")

    def test_unknown_root(self):
        for bad in (endpoint().replace(b"proved",b"alias"),endpoint().replace(b"propext",b"sorryAx"),
                    endpoint()+b"extra\n"):
            with self.assertRaises(ValueError):
                b.reports(bad)
        with self.assertRaises(ValueError):
            b.setup(SRC,dict(PREP,modules={"EraseSite":b.digest(HEAD)}))


class InMemory(unittest.TestCase):
    def setUp(self):
        def install(p):
            p.start()
            self.addCleanup(p.stop)
        install(patch.object(subprocess,"Popen",side_effect=AssertionError("no processes")))
        self.slots=panel()
        self.commands=commands(ROOT,SRC,self.slots)
        self.args=(ROOT,SRC,self.slots,self.commands,PIN,PREP)
        self.stamps=[]
        self.now=10
        self.fault=None
        self.files=fs={b.CHAIN[-1]/"Init.olean":HEAD,b.CHAIN[0]/"Theseus/Support.olean":HEAD}
        dirs={ROOT}
        def mkdir(p,parents=False,exist_ok=False,**kw):
            if p in dirs and not exist_ok:
                raise FileExistsError
            dirs.add(p)
        class Writer(BytesIO):
            def close(out):
                fs[out.path]=out.getvalue()
                super().close()
        def opened(p,mode):
            if mode=="rb":
                return BytesIO(fs[p])
            b.need(mode=="xb" and p not in fs,"overwritten")
            f=Writer()
            f.path=p
            return f
        install(patch.multiple(Path,mkdir=mkdir,open=opened,is_file=lambda p:p in fs,
            is_dir=lambda p:p in dirs,is_symlink=lambda p:False,read_bytes=lambda p:fs[p],
            resolve=lambda p,**kw:p,stat=lambda p:NS(st_size=len(fs[p]),st_nlink=1),
            rglob=lambda p,_:(f for f in fs if str(f).startswith(str(p)+"/"))))
        install(patch.object(b.os.path,"lexists",lambda p:p in fs))
        install(patch.multiple(b,jobs=commands,readers=lambda src:BOOK,get=lambda *args:b"body",
                               validate_tools=lambda p:None,build_plan=build,
                               FROZEN=b.digest(b"".join(parent(m) for m in ALL))))

    def clock(self):
        self.now+=10
        return self.now

    def invoke(self,st,out,err):
        label,_,m=st["name"].partition("-")
        work=out.parent.parent/"work"
        fs=self.files
        fs[out]=fs[err]=b""
        fs[Path(st["argv"][4])]=b"70\n"
        if label=="compile":
            fs[work/st["artifact"]]=HEAD+m.encode()
            if m==b.FINAL:
                fs[out]=endpoint()
            elif m==b.PARENT:
                fs[out]=b"".join(parent(x) for x in b.cases(self.s))
            elif m!="Helper":
                fs[out]=message(m,self.s["arm"]=="blinded")
        elif label=="closure":
            files={"Init":b.CHAIN[-1]/"Init.olean","Theseus.Support":b.CHAIN[0]/"Theseus/Support.olean"}
            files.update({name:work/b.file(name,".olean") for name in ["Helper",*b.targets(self.s)]})
            fs[out]="".join(f"{n}\t{f}\n" for n,f in files.items()).encode()
        else:
            names=b.targets(self.s) if label=="kernel" else ["Helper"]
            fs[out]="".join("replaying "+n+"\n" for n in names).encode()
        return int(self.fault==st["name"])

    def run_one(self,index):
        self.s=self.slots[self.commands[index]["keys"][0]]
        self.stamps.append(b.produce(*self.args,index,self.invoke,self.clock))

    def test_full(self):
        for i in range(44):
            self.run_one(i)
        report=b.check(*self.args,self.stamps)
        self.assertEqual(len(report["pairs"]),11)
        self.assertEqual(report["diagnoses"]["mutations"],48)
        self.assertFalse(report["acceptance"])
        self.assertEqual(report["chargedNs"],report["ownerNs"]+90)
        self.assertEqual(len({j["env"]["LEAN_PATH"] for j in self.commands}),44)
        with self.assertRaises(ValueError):
            b.check(*self.args,self.stamps[:-1])
        with self.assertRaises(FileExistsError):
            self.run_one(2)
        self.files[b.CHAIN[0]/"Theseus/Support.olean"]=b"other"
        with self.assertRaisesRegex(ValueError,"SDK drift"):
            b.check(*self.args,self.stamps)

    def test_mutate(self):
        self.run_one(0)
        folder=ROOT/self.commands[0]["output"]
        path=folder/"receipt.json"
        saved=self.files[path]
        for alter in (lambda x:x["steps"][0].update(exit=1),
                      lambda x:x["view"]["cost"].update(chargedNs=0),
                      lambda x:x["steps"][0]["step"].update(cwd="/other"),
                      lambda x:x["steps"][-1].update(startNs=1)):
            rec=b.parse(saved)
            alter(rec)
            self.files[path]=b.encode(rec)+b"\n"
            stamp=dict(self.stamps[0],sha256=b.digest(self.files[path]))
            with self.assertRaises(ValueError):
                b.read_one(*self.args,0,stamp,BOOK)
        self.files[path]=saved
        self.files[folder/"work/Hidden.olean"]=HEAD
        with self.assertRaisesRegex(ValueError,"inventory"):
            b.read_one(*self.args,0,self.stamps[0],BOOK)

    def test_earlier_root(self):
        self.files[b.CHAIN[0]/"AwardSite.olean"]=HEAD
        with self.assertRaisesRegex(ValueError,"prior root"):
            self.run_one(22)

    def test_parent_drift(self):
        for i in range(22,44):
            self.run_one(i)
        records=[b.read_one(*self.args,i,seal,BOOK) for i,seal in enumerate(self.stamps,22)]
        records[-1]["metrics"]["compile-DiagnosticAudit"]["parents"]["CombinedSite"]["raw"]+=" "
        with self.assertRaisesRegex(ValueError,"parent"):
            b.check_reports(BOOK,records)

    def test_stop(self):
        self.fault="kernel"
        with self.assertRaisesRegex(ValueError,"failed command"):
            self.run_one(0)
        failed=b.parse(self.files[ROOT/self.commands[0]["output"]/"failed.json"])
        self.assertEqual(failed["steps"][-1]["exit"],1)
        self.assertGreater(failed["endNs"],failed["startNs"])

    def test_native(self):
        p=NS(trans={"Generated":["Generated.lean","My.program",["file.cpp"],[],None]})
        f=ROOT/"Generated.lean"
        self.files[f]=("-- Source SHA256 "+b.digest(b"body")+"\ndef My.program : Theseus.Program :=\n{}").encode()
        msg=f"Checked file.cpp as My.program in {f}\n".encode()
        b.native(SRC,p,"Generated",ROOT,msg)
        self.files[f]=self.files[f].replace(b"My.",b"Other.")
        with self.assertRaisesRegex(ValueError,"definition"):
            b.native(SRC,p,"Generated",ROOT,msg)


if __name__=="__main__":
    unittest.main()
