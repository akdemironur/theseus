"""Invented A, B and third-client fixtures. Only new receipt data are checked."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
with patch.object(subprocess,"Popen",side_effect=AssertionError("process")):
    import b1_plain as b
from b1_plain import c, w, pkg, digest, key

def emit(p,v):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes(v if type(v) is bytes else c.encoded(v)+b"\n")
    return digest(p)

def constant(m,n):
    return dict(name=n,index=0,kind="theorem",unsafe=False,partial=False,hasValue=True,
                origin=m,originIndex=0,identical=True,owners=[[m,0]],matches=[[m,0]],
                prior=None,disposition="submit",check="metadata")


class Data(unittest.TestCase):
    def mock(self,target,name,value):
        guard=patch.object(target,name,value)
        guard.start()
        self.addCleanup(guard.stop)

    def setUp(self):
        self.mock(subprocess,"Popen",unittest.mock.Mock(side_effect=AssertionError("process")))
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        tmp=Path(tmp.name)
        root=self.root=tmp/"run"
        sdk=self.sdk=root/"plain-sdk"
        src=tmp/"source"
        audit,occ=b.readers(sdk)
        prefix=tmp/"tools"
        (prefix/"lib/lean").mkdir(parents=True)
        self.mock(w,"ROOT",src)
        self.mock(w,"environment",lambda:dict(PATH="/tools"))
        self.mock(c,"ROOT",src)
        self.mock(c,"default_prefix",lambda:prefix)
        audit.ROOT=src
        audit.default_prefix=lambda:prefix
        self.mock(b,"readers",lambda req:(audit,occ) if req==sdk else None)
        self.mock(pkg,"local_sources",lambda *_:None)
        self.mock(b,"approved_slot",lambda *_:None)
        self.case="install-ba"
        bundles,merits={},{}
        for name in ("A","B","Both"):
            m="Proof"+name
            file="tests/framework/clients/"+m+".lean"
            raw=f"import Init\nnamespace {name}\ntheorem ok : True := by trivial\n".encode()
            pin=emit(src/file,raw)
            plan=dict(name=name,translations=[],exports=[name],sources=[],controls=[],roots=[name+".ok"],
                      parts=[dict(role="result",root="tests/framework/clients",modules=[m])])
            bundles[name]=dict(plan=plan,files=[[file,pin]],pins=[])
            merits[name]=(m,pin)
        self.mock(c,"expectations",lambda _:bundles)
        audit.inventory=lambda n:bundles[n]
        self.mock(pkg,"RESULTS",merits)
        self.mock(pkg,"NORMAL",{self.case:[("Both.ok","Pair.test",7)]})
        self.orders={"Pair.test":["B","A"]}
        self.mock(pkg,"include_orders",lambda _:self.orders)
        self.mock(w,"SIZES",{"Both":(3,8,9)})
        for name in (b.SELF,b.GEN,w.AUDIT/"check.py",w.AUDIT/"Occurrences.lean",b.CLI,Path("lean-toolchain")):
            emit(src/name,b"fixture")
        emit(src/"Theseus/Declarations.lean",b"import Theseus.Parts\n")
        emit(src/"Theseus/Parts.lean",b"import Init\n")
        for d in b.LIBS:
            emit(src/d/"Support.olean",b"fake SDK")
        for mod in ("Declarations","Parts","Applications/Hidden"):
            emit(src/b.LIBS[-1]/"Theseus"/(mod+".olean"),b"fake SDK")
        for mod in c.TOOLS:
            path=mod.replace(".","/")+".lean"
            pin=emit(src/path,b"import Init\n")
            for bundle in bundles.values():
                bundle["pins"].append([path,pin])
        root.mkdir()
        b.stage_sdk(root)
        files={str(f.relative_to(src)):dict(sha256=digest(f)) for f in src.rglob("*") if f.is_file()}
        self.src=dict(commit="1"*40,files=files)
        self.slot=dict(case=self.case,slot="2"*64)
        self.job=b.bind(root,self.src,self.slot,True)
        item,self.bundles=b.expected(self.src,self.case)
        self.item=item
        self.review="3"*64
        folder=self.folder=root/self.job["output"]
        build=self.build=folder/"build"
        kit=folder/"kit"
        for n,data in item["contents"].items():
            for f in data:
                if f=="PackageAudit.lean":
                    raw=c.audit_source([v["plan"] for v in bundles.values()],["ProofA","ProofB","ProofBoth"]).encode()
                elif f=="inputs.json":
                    raw=c.encoded(list(bundles.values()))+b"\n"
                elif f=="lakefile.toml":
                    raw=b'name = "consumer"\n'
                elif f=="lake-manifest.json":
                    raw=b'{"version":"1.3.0","packagesDir":".lake/packages","packages":[],"name":"consumer","lakeDir":".lake","fixedToolchain":false}\n'
                else:
                    raw=(src/f).read_bytes()
                emit(build/f,raw)
                emit(kit/n/f,raw)
        for p in (w.AUDIT/"check.py",w.AUDIT/"Occurrences.lean","plain_lake.py"):
            emit(kit/p,b"fixture")
        emit(kit/"kit.json",item)
        self.logs(build,bundles,audit)
        ref=occ.reference("Both",build)
        rows=[]
        for m in ref["order"]:
            r=ref["modules"][m]
            claims=[n for n,a in ref["claims"].items() if a==m]
            if not claims and m!="PackageAudit":
                claims=[m+".helper"]
            cs=[constant(m,n) for n in claims]
            rows.append(dict(module=m,file=r["file"],imports=r["imports"],sha256=r["sha256"],
                             numConstants=len(cs),constants=cs))
        emit(folder/"occurrences.json",dict(schema="theseus.package.occurrences/1",output=str(build),
            ordinaryCredits=0,modules=rows))
        early=b.setup(item)
        self.steps=[]
        for i,(n,cwd,env,args) in enumerate(b.steps(folder,item)):
            out,err=pkg.streams(folder,n)
            if n in early:
                emit(out,(early[n][0]+"\n").encode())
            if n=="verify":
                emit(out,(json.dumps(dict(case=self.case,coverage=item["coverage"],acceptance=False,
                                          ordinaryCredits=0),sort_keys=True)+"\n").encode())
            emit(err,b"")
            a=(i+1)*100000000
            self.steps.append(dict(name=n,cwd=str(cwd),argv=args,env=env,exit=0,startNs=a,endNs=a+90000000,
              stdout=digest(out),stderr=digest(err),snapshot=early[n][1] if n in early else w.snapshot(build)))
        self.rec=b.supervisor(folder,item,self.job,self.review,1,700000000,self.steps,w.snapshot(sdk))

    def logs(self,build,bundles,audit):
        for i,(role,n,cmd,args,dirs,obj) in enumerate(audit.schedule([b["plan"] for b in bundles.values()],False)):
            log=build/"logs"/n
            if obj:
                args[4]=str(build/obj)
                pin=emit(build/obj,b"olean00"+b"4.37.1\0"+n.encode())
            else:
                pin=None
            roots=[*(build/d for d in dirs),*audit.search_roots(c.default_prefix())]
            emit(log/"command.json",dict(cwd=str(build),cmd=cmd,args=args,LEAN_PATH=":".join(map(str,roots))))
            text=""
            if role=="scope":
                text="".join(f"'{r}' does not depend on any axioms\n" for r in self.item["coverage"]["claims"])
            if role=="replay":
                text="".join(f"replaying {m}\n" for m in args[1:])
            emit(log/"stdout",text.encode())
            emit(log/"stderr",b"")
            emit(log/"status.json",dict(startMs=400+3*i,endMs=402+3*i,elapsedMs=2,sha256=pin,exit=0))
        emit(build/"verified.json",self.item["coverage"]["claims"])

    def checked(self):
        for row in self.rec["steps"][-2:]:
            row["snapshot"]=w.snapshot(self.build)
        before=dict(command=key(self.job),startNs=1,endNs=700000000,exit=0,
                    sha256=emit(self.folder/"receipt.json",self.rec))
        return b.check_plain(self.root,self.src,self.slot,self.job,self.review,before)

    def test_reconstructed(self):
        got=self.checked()
        self.assertEqual(got["ownerMs"],dict(A=2,B=2,Both=2,shared=12))
        self.assertEqual(got["installationOrder"],["B","A","Both"])
        self.assertEqual(got["childMs"],18)
        self.assertFalse(got["acceptance"])

    def test_isolated_costs(self):
        got = self.checked()
        self.assertEqual(got["roleMs"], dict(result=6, tool=8, scope=2, replay=2))
        self.assertEqual(sum(got["ownerMs"].values()), sum(got["roleMs"].values()))
        self.assertEqual(self.steps[-1]["env"]["LEAN_PATH"].split(":")[:-1],
                         [str(self.sdk / d) for d in b.LIBS])
        self.assertNotIn("source-sdk", self.steps[-1]["env"]["LEAN_PATH"])
        self.steps[-1]["env"]["LEAN_PATH"] = str(self.root / "source-sdk")
        with self.assertRaisesRegex(ValueError, "stage occurrences"):
            self.checked()

    def test_merged(self):
        self.rec["steps"][1]["snapshot"]=self.rec["steps"][2]["snapshot"]
        with self.assertRaisesRegex(ValueError,"stage first"):
            self.checked()

    def test_include(self):
        self.orders["Pair.test"]=["A","B"]
        with self.assertRaisesRegex(ValueError,"selected client order"):
            self.checked()

    def test_kit(self):
        emit(self.folder/"kit"/"Both"/"Old.olean",b"extra")
        with self.assertRaisesRegex(ValueError,"kit bytes"):
            self.checked()

    def test_job(self):
        self.job["argv"].append("--other")
        with self.assertRaisesRegex(ValueError,"reviewed plain job"):
            self.checked()

    def test_first_only(self):
        item=dict(self.item,order=["B"])
        setup=b.setup(item)
        self.assertEqual(list(setup),["prepare","first"])
        self.assertEqual(json.loads(setup["first"][0]),["common","B","audit"])

    def test_charge(self):
        path=self.folder/"stdout"
        ack=c.read(path)
        ack["coverage"]["charge"]["ProofA"]="Both"
        self.rec["steps"][-2]["stdout"]=emit(path,(json.dumps(ack,sort_keys=True)+"\n").encode())
        with self.assertRaisesRegex(ValueError,"verifier coverage"):
            self.checked()

    def test_clock(self):
        self.rec["steps"][2]["endNs"]=401000000
        with self.assertRaisesRegex(ValueError,"stage clock"):
            self.checked()

    def test_object(self):
        f=self.build/"proofs"/"ProofBoth.olean"
        f.write_bytes(f.read_bytes()+b"changed")
        with self.assertRaisesRegex(ValueError,"status ProofBoth"):
            self.checked()

    def test_project(self):
        emit(self.build/"old.olean",b"shadow")
        with self.assertRaisesRegex(ValueError,"unexpected"):
            self.checked()

    def test_sdk_imports(self):
        lib = self.sdk/b.LIBS[-1]
        self.assertFalse((lib/"Theseus/Applications").exists())
        self.assertFalse((lib/"Support.olean").exists())
        self.assertTrue((lib/"Theseus/Parts.olean").is_file())
        with self.assertRaises(FileExistsError):
            b.stage_sdk(self.root)
        emit(w.ROOT/"Theseus/Parts.lean",b"import Theseus.Applications.Hidden\n")
        with self.assertRaisesRegex(ValueError, "application in SDK"):
            b.sdk_files()

    def test_sdk(self):
        emit(self.sdk/"tests"/"Extra.olean",b"extra")
        with self.assertRaisesRegex(ValueError,"standalone SDK"):
            self.checked()

    def test_cost(self):
        f=self.build/"logs"/"ProofA"/"status.json"
        emit(f,dict(c.read(f),elapsedMs=3))
        with self.assertRaisesRegex(ValueError,"status ProofA"):
            self.checked()

    def test_visibility(self):
        f=self.build/"logs"/"ProofA"/"command.json"
        emit(f,dict(c.read(f),LEAN_PATH="/other"))
        with self.assertRaisesRegex(ValueError,"visibility"):
            self.checked()

    def test_replay(self):
        emit(self.build/"logs"/"replay"/"stdout",b"replaying PackageAudit\n")
        with self.assertRaisesRegex(ValueError,"kernel replay"):
            self.checked()

    def test_coverage(self):
        f=self.folder/"occurrences.json"
        raw=c.read(f)
        raw["modules"].pop()
        self.rec["steps"][-1]["stdout"]=emit(f,raw)
        with self.assertRaisesRegex(ValueError,"ordered module coverage"):
            self.checked()


if __name__=="__main__":
    unittest.main()
