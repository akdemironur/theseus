"""Invented source trees and role plans. No original recipe or evidence is read."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import plain_lake as p


class Reader:
    TOOLS = ["DemoHelper"]
    GROUPS = {"A":["A"],"B":["B"],"Both":["A","B","Both"]}
    def __init__(self,source):
        self.source=source

    def inventory(self,n):
        src = [n+".cpp",n+"/Client.lean"]
        return dict(plan=dict(name=n,roots=[n+".good"],controls=[n+".reject"]),
                    files=[[s,p.sha(p.read(self.source/s))] for s in src])

    def module_list(self,plan):
        return [plan["name"],plan["name"]+"Client"]

    def audit_source(self,plans,modules):
        return "".join("import "+m+"\n" for m in modules)

    def declarations(self,files,plans):
        for plan in plans:
            for s in [plan["name"]+".cpp",plan["name"]+"/Client.lean"]:
                p.read(files[s])

    @staticmethod
    def encoded(o):
        return json.dumps(o,sort_keys=True).encode()

    @staticmethod
    def read(f):
        return json.loads(p.read(f))

    @staticmethod
    def same(x,y,why):
        p.need(x==y,why)

    def schedule(self,plans,_):
        def build(name,role,src,visible):
            obj = ("native/" if role=="native" else "proofs/")+name+".olean"
            return role,name,"lean",["-j1","-R",".","-o",obj,src],visible,obj
        modules = []
        for plan in plans:
            n,m = self.module_list(plan)
            modules.extend([n,m])
            yield build(m,"public",n+"/Client.lean",["proofs"])
        for plan in plans:
            n = plan["name"]
            source = "native/"+n+".lean"
            for action,extra in (("write",["--write"]),("check",[])):
                yield action,action+"-"+n,"old/cli",["import",n+".cpp",source,*extra],[],source
            yield build(n,"native",source,[])
        yield build("DemoHelper","tool","DemoHelper.lean",["proofs"])
        yield build("PackageAudit","scope","PackageAudit.lean",["proofs","native","witness"])
        yield "replay","replay","leanchecker",["-v","PackageAudit",*modules,*self.TOOLS],["proofs","native","witness"],None


class Fixture(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base=root=Path(tmp.name)
        self.kit,self.out,self.src,self.sdk,self.prefix=[root/n for n in ("kit","build","producer","sdk","test")]
        p.emit(self.src/"DemoHelper.lean",b"import Init")
        p.emit(self.src/"lean-toolchain",b"test")
        for file in ("Occurrences.lean","check.py"):
            p.emit(self.src/p.AUDIT/file,b"synthetic")
        for n in ("A","B","Both"):
            p.emit(self.src/(n+".cpp"),b"int main() { return 0; }")
            p.emit(self.src/n/"Client.lean",b"import Init")
        for path in [self.sdk/".lake/packages"/n/".lake/build/lib/lean"
                     for n in ("Qq","batteries","iris/Iris")]+[self.sdk/".lake/build/lib/lean",self.prefix/"lib/lean"]:
            path.mkdir(parents=True)
        p.emit(self.sdk/"lean-toolchain",b"test")
        for guard in (patch.object(p,"reader",return_value=Reader(self.src)),
                      patch.object(p,"SIZES",new={"A":(2,4,7),"B":(2,4,7),"Both":(6,8,15)}),
                      patch.object(subprocess,"Popen",side_effect=AssertionError("no process"))):
            guard.start()
            self.addCleanup(guard.stop)

    def generate(self,case="install-ba"):
        self.pin = p.prepare(self.src,case,self.kit)
        self.item = p.authenticate(self.kit,self.pin)
        self.src.rename(self.base/"unavailable")
        return p.install(self.kit,self.item,self.out,False)

    def context(self):
        return p.context(self.kit,self.item,self.out,self.sdk,self.prefix)

    def test_isolated(self):
        self.assertEqual(self.generate("install-a"),["common","A","audit"])
        self.assertFalse((self.out/"B.cpp").exists())
        self.assertFalse(any(self.out.rglob("*.olean")))
        _,plans,jobs,_,_ = self.context()
        self.assertEqual([m["name"] for m in plans],["A"])
        self.assertEqual(len(jobs),7)
        with self.assertRaises(ValueError):
            p.install(self.kit,self.item,self.out,True)

    def test_add(self):
        self.assertEqual(self.generate(),["common","B","A"])
        self.assertFalse((self.out/"Both.cpp").exists())
        with self.assertRaises(ValueError):
            self.context()
        self.assertEqual(p.install(self.kit,self.item,self.out,True),["Both","audit"])
        _,plans,jobs,_,roots=self.context()
        self.assertEqual([m["name"] for m in plans],["A","B","Both"])
        self.assertEqual([m for m,_,_ in jobs],self.item["coverage"]["jobs"])
        self.assertEqual(self.item["coverage"]["charge"]["BothClient"],"Both")
        self.assertEqual(self.item["coverage"]["charge"]["replay"],"shared")
        steps={n:cmd for n,cmd,_ in jobs}
        self.assertEqual(steps["AClient"]["LEAN_PATH"],str(self.out/"proofs")+":"+roots)
        self.assertEqual(steps["write-Both"]["LEAN_PATH"],roots)
        self.assertEqual(steps["write-Both"]["cmd"],str(self.sdk/".lake/build/bin/theseus"))
        self.assertEqual(steps["write-Both"]["args"][:-1],steps["check-Both"]["args"])
        self.assertNotIn("SourcePackage",str(steps))
        self.assertNotIn(str(self.src),str(steps))
        self.assertEqual(steps["replay"]["args"][1:],self.item["coverage"]["replay"])
        with self.assertRaises(ValueError):
            p.install(self.kit,self.item,self.out,True)

    def test_tampered(self):
        self.generate()
        (self.kit/"A"/"A.cpp").write_text("drift")
        with self.assertRaises(ValueError):
            p.authenticate(self.kit,self.pin)
        (self.out/"A.cpp").write_text("drift")
        with self.assertRaises(ValueError):
            p.install(self.kit,self.item,self.out,True)

    def test_shadow(self):
        self.generate("install-b")
        p.emit(self.sdk/".lake/build/lib/lean/BClient.olean",b"stale")
        with self.assertRaisesRegex(ValueError,"shadowed module"):
            self.context()

    def test_missing(self):
        self.generate("install-ab")
        p.install(self.kit,self.item,self.out,True)
        (self.out/"Both.cpp").rename(self.base/"lost.cpp")
        with self.assertRaises(ValueError):
            self.context()

    def test_stale_object(self):
        self.generate("install-ab")
        p.emit(self.out/"B.olean",b"prebuilt")
        with self.assertRaises(ValueError):
            p.install(self.kit,self.item,self.out,True)

    def test_producer(self):
        self.generate("install-b")
        (self.sdk/"examples/deterministic").mkdir(parents=True)
        with self.assertRaisesRegex(ValueError,"producer in SDK"):
            self.context()


if __name__=="__main__":
    unittest.main()
