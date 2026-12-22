"""No producer, SDK staging, reader command, compiler or server may run."""
from copy import deepcopy
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch
import unittest


def deny(event,_):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(deny)
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_prep as t
from b1_prep import c,pkg,stamp,sdk,w


class Files(dict):
    def __missing__(self,path):
        self[path]=dict(sha256=t.digest(w.ROOT/path))
        return self[path]


class Registration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix=t.cov.policies()[1]
        cls.slots=t.roster(cls.matrix)
        cls.src=dict(commit="c"*40,files=Files())
        cls.work=Path(cls.enterClassContext(TemporaryDirectory())).resolve()

    def test_series(self):
        def plan(slots,routes=None):
            return t.proposals(self.work,self.src,slots,routes,self.matrix)
        jobs,missing=plan(self.slots)
        self.assertFalse(missing)
        self.assertEqual(len({j["output"] for j in jobs.values()}),4)
        self.assertEqual([j["argv"][-2] for j in jobs.values()],["A","B","Both","Both"])
        approved={k:dict(command=t.key(j),ordinal=0,output=j["output"],wave=i)
                  for i,(k,j) in enumerate(jobs.items(),1)}
        self.assertEqual(plan(self.slots,approved)[0],jobs)
        self.assertEqual(list(self.work.iterdir()),[])
        a,b,ba,ab=jobs
        for field in ("command","output","ordinal","wave"):
            bad=deepcopy(approved)
            bad[ab][field]=1 if field=="ordinal" else approved[ba][field]
            with self.assertRaises(ValueError):
                plan(self.slots,bad)
        for names in [(a,b,ab),(a,b,ab,ba)]:
            with self.assertRaises(ValueError):
                plan({k:self.slots[k] for k in names})
        for field in ("cohort","input","controls","replay","trial","case"):
            bad=deepcopy(self.slots)
            bad[ab][field]=None
            with self.assertRaises(ValueError):
                plan(bad)

    def test_distinct_from_packages(self):
        for s in self.slots.values():
            job=t.descriptor(self.work,self.src,s,self.matrix)
            where=self.work/job["output"]
            template,child=t.package(where,self.src,s["case"],self.matrix)
            delivery=pkg.bind(self.work,self.src,template)
            self.assertEqual(job["argv"],child["argv"])
            self.assertEqual(job["env"],child["env"])
            self.assertNotEqual(delivery["argv"],child["argv"])
            self.assertNotEqual(delivery["env"],child["env"])
            self.assertNotEqual(delivery["keys"],job["keys"])
            self.assertEqual(job["keys"],["slot/"+s["slot"]])
            self.assertEqual(s["controls"],t.CONTROLS)

    def test_missing_input_and_producer_path(self):
        for case in t.CASES:
            folder=self.work/case
            bundles=c.expectations(pkg.ORDER[case][-1])
            files={p:w.ROOT/p for e in bundles.values() for p,_ in e["files"]}
            search,=[env["LEAN_PATH"] for n,_,env,_ in pkg.steps(folder/"source",case) if n=="verify"]
            tests=t.controls(folder,case,files,search)
            self.assertEqual(list(tests),t.CONTROLS[:2])
            drop=tests[t.CONTROLS[0]]["removed"]
            with self.assertRaisesRegex(ValueError,"missing include"):
                t.controls(folder,case,{k:v for k,v in files.items() if k!=drop},search)
            for p in (search+":",str(w.ROOT)+":"+search,search+":x",search+":"+str(folder)):
                with self.assertRaises(ValueError):
                    t.controls(folder,case,files,p)
            with self.assertRaisesRegex(ValueError,"control accepted"):
                t.rejected(lambda:None,"ignored")
            with self.assertRaisesRegex(ValueError,"negative diagnosis"):
                t.rejected(lambda:t.need(False,"other"),"missing")

    def test_precise_tutorial(self):
        files=t.sources(list(self.slots.values()))
        self.assertTrue(set(stamp.originals(True))<=set(files))
        support=sdk.support_modules()
        for name,data in stamp.material(True).items():
            if name.endswith(".lean"):
                for line in data.decode().splitlines():
                    if line.startswith("import Theseus."):
                        self.assertIn(line[7:].replace(".","/"),support)
        for case in t.CASES:
            full=case==t.AB
            commands=list(t.side_steps(self.work/case,full))
            modules=stamp.ALL if full else stamp.BASIC
            names=[r["name"] for r in commands]
            self.assertEqual([x for x in names if x in modules],modules)
            self.assertEqual(commands[names.index("replay")]["argv"],["leanchecker","-v",*modules])
            self.assertEqual([x["name"] for x in commands if x["producer"]],["edit"] if full else [])
            for step in commands:
                if not step["producer"]:
                    self.assertNotIn(str(w.ROOT),step["env"]["LEAN_PATH"])
            if full:
                self.assertLess(names.index("StampClient"),names.index("StampProvider"))
                self.assertLess(names.index("StampClient"),names.index("write-RevisedHeader"))
                self.assertEqual(names[-2:],["replay","edit"])
                for m in stamp.UNITS:
                    a=commands[names.index("write-"+m)]
                    b=commands[names.index("check-"+m)]
                    self.assertEqual(a["argv"],[*b["argv"],"--write"])
                    self.assertEqual(a["cwd"],b["cwd"])
                self.assertEqual(commands[-1]["argv"][2],str(w.SELF))

    def test_diagnostics(self):
        valid="\n".join([*stamp.SITE,"⊢ obligation"])+"\n"
        probe="'Stamp.broken' depends on axioms: [propext]\n'Stamp.repaired' does not depend on any axioms\n"
        replay="".join("replaying "+n+"\n" for n in stamp.ALL[::-1])
        for name,good,bad in [
            ("StampProvider",valid,valid.replace("6:9","6:8")),
            ("StampProbe",probe,probe.replace("broken","repaired")),
            ("StampProbe",probe,probe.replace("propext","unknown")),
            ("StampProbe",probe,probe+probe),
            ("replay",replay,replay.replace("StampEdit","StampMain")),
            ("replay",replay,replay.replace("replaying StampLink\n",""))]:
            stamp.validate_text(name,good,stamp.ALL,self.work)
            with self.assertRaises(ValueError):
                stamp.validate_text(name,bad,stamp.ALL,self.work)

    def test_partition(self):
        good=t.times(10,100,("sdk",10,13),("source",15,81),("test",81,95))
        self.assertEqual(good["unassignedNs"]+sum(good["stepsNs"].values()),90)
        for bad in (("later",80,100),("source",90,91),("later",90,101),("later",False,99),("later",95,94)):
            with self.assertRaises(ValueError):
                t.times(10,100,("source",11,81),bad)

    def fixture(self):
        # Only synthetic streams and placeholder object headers. No invocation.
        with self.subTest("control inputs"):
            folder=Path(self.enterContext(TemporaryDirectory()))
            log={"StampModel":"",
                 "StampProbe":"'Stamp.broken' depends on axioms: [propext]\n"
                              "'Stamp.repaired' does not depend on any axioms\n",
                 "replay":"replaying StampProbe\nreplaying StampModel\n"}
            entries={}
            for i,step in enumerate(t.side_steps(folder,False)):
                name=step["name"]
                if name!="replay":
                    (folder/"stamp").mkdir(exist_ok=True)
                    (folder/"stamp"/(name+".olean")).write_bytes(b"olean\0\0"+b"4.37.1\0")
                out,err=t.streams(folder,name)
                out.parent.mkdir(parents=True)
                out.write_text(log[name])
                err.write_bytes(b"")
                entries[name]=t.event(folder,step,i*2+1,i*2+2)
            work=folder/"stamp"
            for f,data in stamp.material(False).items():
                (work/f).write_bytes(data)
            return folder,entries

    def test_control_fixture(self):
        with self.subTest("control reader"):
            folder,entries=self.fixture()
            work=folder/"stamp"
            self.assertFalse(stamp.validate(work,False,entries)["full"])
            (work/"StampProbe.lean").write_text(stamp.PROOF.replace("Stamp.broken","Stamp.repaired"))
            with self.assertRaisesRegex(ValueError,"tutorial copy"):
                stamp.validate(work,False,entries)
            (work/"StampProbe.lean").write_text(stamp.PROOF)
            (work/"Previous.olean").write_text("extra")
            with self.assertRaisesRegex(ValueError,"unexpected"):
                stamp.validate(work,False,entries)


    def test_reconciliation(self):
        folder,events=self.fixture()
        slot=next(iter(self.slots.values()))
        template,nested=t.package(folder,self.src,slot["case"],self.matrix)
        package=folder/nested["output"]
        project=package/"project/packages/A"
        project.mkdir(parents=True)
        manifest=package/"bundles/A/bundle.json"
        manifest.parent.mkdir(parents=True)
        manifest.write_bytes(b"{}")
        job=dict(nested,keys=["slot/"+slot["slot"]],output=folder.name)
        ready=folder/sdk.SOURCE
        ready.mkdir()
        (ready/"sample").write_bytes(b"provisional")
        trusted=dict(sdk=w.snapshot(ready))
        before=dict(command=t.key(nested),startNs=3,endNs=5,exit=0,sha256="a"*64)
        fake="target installationOrder includeOrders normal claims children moduleAcknowledgements elapsedNs childMs ownerMs roleMs duplicateChecks".split()
        reading=dict(dict.fromkeys(fake),target="A",case="install-a",installationOrder=["A"],ordinaryCredits=0)
        self.enterContext(patch.object(pkg,"check_source",return_value=reading))
        self.enterContext(patch.object(sdk,"check_sdk",return_value=trusted["sdk"]))
        files={f:w.ROOT/f for f in c.sources(c.recipe("A"))}
        self.enterContext(patch.object(c,"installed",return_value=([c.recipe("A")],files,{})))
        raw=dict(startNs=1,endNs=15,sdkEndNs=2,source=before,
                 events=[dict(e,startNs=e["startNs"]+5,endNs=e["endNs"]+5) for e in events.values()])
        def observe(row):
            return t.observe(folder,self.src,slot,job,"0"*64,trusted,(template,nested),row,False)
        verdict=observe(raw)
        self.assertEqual(set(verdict["controls"]),set(slot["controls"]))
        self.assertEqual(set(verdict["roles"]),set(slot["replay"]))
        self.assertIsNone(verdict["edit"])
        self.assertFalse(verdict["acceptance"] or verdict["transferSealsChecked"])
        for k,v in (("startNs",2),("exit",False),("stdout","0"*64),("producer",True),("argv",[])):
            bad=deepcopy(raw)
            bad["events"][0][k]=v
            with self.assertRaises(ValueError):
                observe(bad)
        with self.assertRaises(ValueError):
            observe(dict(raw,events=raw["events"][:-1]))


if __name__=="__main__":
    unittest.main()
