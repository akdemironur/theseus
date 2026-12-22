"""Synthetic, process-free. No released drivers or results are invoked or imported."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace as NS
import unittest
from unittest.mock import patch


def deny(event,args):
    if event in {"os.exec","os.spawn","os.fork","os.system","subprocess.Popen","socket.connect","os.posix_spawn"}:
        raise AssertionError(event)


sys.addaudithook(deny)
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE),str(Path.cwd()/"verification/deterministic")]
import b1_legacyprice as a
from b1_legacyprice import view as v, digest, key


def write(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(data if isinstance(data,str) else v.pretty(data))
    return digest(path)


class Synthetic(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.clock = dict(startNs=1,endNs=200_000_000_001)

    def test_routes(self):
        self.assertEqual(a.KEYS,["legacy/"+n for n in ("measurement-legacy","measurement-framework","effort","stress")])
        old,now,cost,stress = [a.recipe(self.root,n) for n in a.NAMES]
        self.assertEqual(list(map(len,[old,now,cost,stress])),[2,2,6,2])
        self.assertEqual([s["argv"][3] for s in stress],["--run","--check"])
        self.assertNotIn("THESEUS_BASELINE",stress[0]["env"])
        self.assertEqual([s["argv"][3] for s in old],["run","report"])
        self.assertEqual(old[0]["env"]["THESEUS_BASELINE"],old[0]["env"]["THESEUS_PROJECT"])
        self.assertNotEqual(old[0]["env"]["THESEUS"],now[0]["env"]["THESEUS"])
        self.assertEqual(now[0]["env"]["THESEUS_PROJECT"],str(a.ROOT))
        self.assertEqual(cost[3]["argv"][-1],str(self.root/"legacy-effort/cost/spans.json"))
        self.assertEqual(cost[4]["argv"][-1],str(self.root/"legacy-effort/cost/replacement.json"))
        for plan in [old,now,cost,stress]:
            for i,s in enumerate(plan):
                self.assertEqual(s["argv"][:2],["python3","-B"])
                self.assertTrue(s["env"]["EPHYRA_REGRESSIONS_DIR"].endswith(f"/regressions-{i}"))
        with self.assertRaises(ValueError):
            a.recipe(self.root,"launch-build")

    def test_approval(self):
        src = dict(commit="a"*40,tree="b"*40)
        current = dict(revision=src["commit"],tree=src["tree"],review="c"*64,
                       observation="d"*64,endNs=2,acceptance=False,status="checked-observations",
                       schema=a.build.SCHEMA,command=key({}))
        with patch.object(a.build,"bind",return_value={}),patch.object(a.build,"reservation",return_value={}), \
             patch.object(a.build,"artifacts",return_value={}):
            def check(stage,launch,**change):
                a.prerequisite(self.root,src,"c"*64,3,stage,dict(current,**change),launch)
            check("stress",None)
            for name in a.NAMES[:-1]:
                with self.assertRaises(ValueError):
                    check(name,None)
            for change in [dict(tree="a"*40),dict(endNs=4),dict(acceptance=True),dict(command=key(0))]:
                with self.assertRaises(ValueError):
                    check("stress",None,**change)
            with self.assertRaises(ValueError):
                check("stress",current)

    def test_machine(self):
        deps = {k:self.root/k for k in ("Qq","iris","batteries")}
        cli = self.root/"command"
        manifest = self.root/"lake-manifest.json"
        order = [*(str(deps[k]/v.panel.LIB) for k in ("Qq","batteries","iris")),
                 str(v.ROOT/v.panel.LIB),str(self.root/"lib/lean")]
        info = dict(cli=str(cli),cli_sha256=write(cli,"fake"),pins=write(manifest,{}),
                    threads=1,stage_timeout_s=240,tools=dict.fromkeys(["clang++-22","lake","lean"],"version"),
                    cpus=1,memory_bytes=1024,cpu="fake",platform="test",python="3",head="head",
                    lean_path=":".join(order),toolchain=v.LEAN,heartbeats=25000000)
        with patch.object(v,"prefix",return_value=self.root),patch.object(v,"dependency_roots",return_value=deps):
            def check(**change):
                write(self.root/"machine.json",dict(info,**change))
                return v.machine(self.root,self.root,cli,"head")
            self.assertEqual(check(),info)
            for change in [dict(head="wrong"),dict(lean_path=":".join(reversed(order))),dict(threads=True),
                           dict(heartbeats=0),dict(cli_sha256="0"*64)]:
                with self.assertRaises(ValueError):
                    check(**change)

    def test_ambient_links(self):
        name = "measurement-framework"
        steps = a.recipe(self.root,name)
        out = a.base(self.root,name)
        for leaf in ("tmp","runs","regressions-0","regressions-1"):
            (out/leaf).mkdir(parents=True)
        for step in steps:
            step["env"]["THESEUS_PROJECT"] = str(self.root)
            write(out/step["log"],"")
        write(out/"commands.json",[])
        module = Path("Theseus/Demo.olean")
        prod = self.root/v.panel.LIB/module
        write(prod,"synthetic")
        path = out/"runs/000-0-fresh"/module
        path.parent.mkdir(parents=True)
        path.symlink_to(prod)
        a.inventory(out,name,steps)
        for leaf in (out/"runs/027-0-fresh",out/"runs/000-0-fresh/Theseus/Wrong.olean"):
            leaf.symlink_to(prod)
            with self.assertRaises(ValueError):
                a.inventory(out,name,steps)
            leaf.unlink()

    def test_bound_clock_and_payload(self):
        name = "stress"
        steps = a.recipe(self.root,name)
        out = a.base(self.root,name)
        records = []
        for leaf in ("tmp","paired","regressions-0","regressions-1"):
            (out/leaf).mkdir(parents=True)
        for i,step in enumerate(steps):
            records.append(dict(step,startNs=2+i,endNs=3+i,peakKiB=8,userUs=1,systemUs=1,exit=0,
                                sha256=write(out/step["log"],"synthetic")))
        src = dict(commit="a"*40,tree="b"*40)
        job = dict(output=out.name,env=steps[0]["env"])
        args = self.root,src,job,"c"*64
        verdict = dict(observation="0"*64)
        with patch.object(a,"bind",return_value=job),patch.object(a,"dispatch",return_value=steps), \
             patch.object(v,"stress",side_effect=lambda *a: dict(measurements=40)):
            write(out/"commands.json",records)
            receipt = a.supervisor(*args,verdict,None,1,4)
            stamp = dict(startNs=1,endNs=4,exit=0,command=key(job),sha256=write(out/"receipt.json",receipt))
            def check():
                return a.check(*args,stamp,verdict,None)
            self.assertFalse(check()["acceptance"])
            for change in [dict(startNs=2),dict(exit=1),dict(peakKiB=0),dict(argv=steps[0]["argv"])]:
                write(out/"commands.json",[records[0],dict(records[1],**change)])
                with self.assertRaises(ValueError):
                    check()
            write(out/"commands.json",records)
            receipt["result"]["measurements"] = 39
            stamp.update(sha256=write(out/"receipt.json",receipt))
            with self.assertRaises(ValueError):
                check()

    def test_read_only_projection(self):
        synthetic = '''import subprocess
def query(names,modules,out):
    """Synthetic emitter."""
    for item in names:
        assert item
    imports = "header"
    text = imports + " " + str(len(modules))
    (out / 'Query.lean').write_text(text)
    raise AssertionError
def write():
    raise AssertionError
if __name__ == "__main__":
    raise AssertionError
'''
        path = self.root/v.COST
        digest_ = write(path,synthetic)
        with patch.object(v,"ROOT",self.root),patch.dict(v.PIN,{v.COST:digest_}):
            mod = v.local(v.COST,consume=lambda folder,names,text:[folder,names,text])
            self.assertFalse(hasattr(mod,"subprocess") or hasattr(mod,"write"))
            self.assertEqual(mod.query(["A"],[],self.root),[self.root,["A"],"header 0"])
            self.assertFalse((self.root/"Query.lean").exists())
            write(path,synthetic+"\n")
            with self.assertRaises(ValueError):
                v.local(v.COST)

    def test_stage(self):
        records = []
        recipes = [("proof",["lean"],"Proof.olean"),("control",["wrong"],None)]
        for name,cmd,artifact in recipes:
            log = write(self.root/(name+".log"),"synthetic")
            write(self.root/(name+".rss"),"5\n")
            row = dict(stage=name,command=cmd,wall_s=0.2,peak_kib=5,log=log,timeout=False,
                       returncode=int(name=="control"))
            if artifact:
                row.update(artifact=write(self.root/artifact,"demo"),bytes=4,self_seconds={},
                           heartbeat_profile=write(self.root/"proof.json",dict(threads=[])))
            records.append(row)
        def check(**mutation):
            write(self.root/"stages.json",[records[0],dict(records[1],**mutation)])
            return v.stages(self.root,recipes,True)
        self.assertIsNone(check()[0]["sampledHb"])
        for change in (dict(peak_kib=2),dict(peak_kib=True),dict(timeout=True),dict(returncode=0),
                       dict(log=key("wrong")),dict(command=["fake"]),dict(extra=2)):
            with self.assertRaises(ValueError):
                check(**change)
        write(self.root/"Proof.olean","dame")
        with self.assertRaises(ValueError):
            check()

    def test_paired(self):
        recipes,rows,stream = [],[],""
        for axis in ("updates","depth","calls","live"):
            for n in (1,2,4,8,16):
                for rep in ("first","warm"):
                    name = f"{axis}-{n:02}-{rep}"
                    recipe = dict(name=name,axis=axis,size=n,repetition=rep,answer=1,
                                  target="body" if axis in ("updates","depth") else "client")
                    recipes.append(recipe)
                    rows.append(dict(name=name,status="proved and witnessed",failure=None,elapsed=1.0,profile_units=2))
                    stream += name+" proved and witnessed  1.0\n"
                    write(self.root/name/"control.log","⊢ wrong result 2")
        driver = NS(report=lambda result,mode:dict(batches={},rows=result),table=lambda d:"table\n",
                    trial=lambda path,item:rows[recipes.index(item)],stages=lambda body:body)
        for name in ("machine.json","plan.json","summary.json"):
            write(self.root/name,driver.report(rows,None))
        write(self.root/"summary.md","table\n")
        def stages(path,body,control):
            return [dict(stage=s,sampledHb=2) for s in ["proof","replay-proof","replay-all"]+
                    ["x"]*(11 if body else 10)]
        with patch.object(v,"stages",side_effect=stages):
            logs = [stream+"table\n\n"]*2
            def check():
                return v.paired(dict(recipes=recipes),self.root,driver,logs,self.clock)
            self.assertEqual(sum(len(c["details"]) for c in check()["charges"]),540)
            for item,field,bad in [(rows[1],"status","failed"),(rows[0],"failure","proof"),
                                   (rows[2],"profile_units",4),(recipes[2],"repetition","warm"),
                                   (self.clock,"endNs",10),(logs,1,"")]:
                save,item[field] = item[field],bad
                with self.assertRaises(ValueError):
                    check()
                item[field] = save
            write(self.root/recipes[5]["name"]/"control.log","⊢ 12")
            with self.assertRaises(ValueError):
                check()

    def test_meter(self):
        cases,rows = [],[]
        for i in range(27):
            cases.append(dict(id=i%21,target=i,attempts=[{"class":"legacy"}]))
            for label in ("fresh","repeat"):
                folder = self.root/f"{i:03}-0-{label}"
                write(folder/"Trial.lean","synthetic")
                write(folder/"stages.json",[])
                rows.append(dict(id=i%21,target=i,attempt=0,eligible=True,outcome="complete proof",
                                 failure=None,wall_s=1,**{"pass":label,"class":"legacy"}))
        report = dict(rows=rows,scope="comparison",eligible=dict(completed_tasks=21))
        for path in ("machine.json","inputs.json"):
            write(self.root/path,{})
        with patch.object(v,"stages",return_value=[dict(wall_s=1)]):
            def check():
                write(self.root/"summary.json",report)
                return v.measured(self.root,dict(cases=cases),report,[v.pretty(report)]*2,
                                  self.clock,NS(commands=lambda *_:()))
            self.assertEqual(len(check()["charges"]),54)
            for item,field,bad in ((rows[0],"pass","repeat"),(rows[1],"wall_s",2),
                                   (rows[1],"eligible",False),(report["eligible"],"completed_tasks",20),
                                   (rows[-1],"outcome","failed proof")):
                save,item[field] = item[field],bad
                with self.assertRaises(ValueError):
                    check()
                item[field] = save

    def test_terms(self):
        mod = "Theseus.Context"
        first = [mod,["Init"]]
        root = ["A",mod,"theorem",3,5,["B"]]
        child = ["B",mod,"definition",1,2,[]]
        write(self.root/"Query.lean","request")
        def check(*rows):
            write(self.root/"terms.jsonl","".join(json.dumps(r)+"\n" for r in rows))
            return v.term_data(self.root,{"A"},"request")
        self.assertEqual(len(check(first,root,child)[0]),2)
        for bad in [(first,root),(first,root,child,root),(first,child,first),
                    (first,root,child,["C",*child[1:]]),(["../fake",[]],root,child),
                    (first,[*root[:3],False,0,["B"]],child)]:
            with self.assertRaises(ValueError):
                check(*bad)
        write(self.root/"Query.lean","request changed")
        with self.assertRaises(ValueError):
            check(first,root,child)

    def test_calibration(self):
        marker = "Reference body and client declaration charges reproduced\n"
        log = ".....\n"+"-"*70+"\nRan 5 tests in 0.002s\n\nOK\n"+marker
        v.calibration(log)
        for bad in (marker+log,log.replace("OK","FAILED"),log.replace("5 tests","4 tests")):
            with self.assertRaises(ValueError):
                v.calibration(bad)


if __name__=="__main__":
    unittest.main()
