"""Only synthetic data and public script literals. No generated trial or child process."""
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch
import unittest


def reject(event, args):
    if event in {"os.exec","os.spawn","os.fork","subprocess.Popen","socket.connect","os.posix_spawn","os.system"}:
        raise AssertionError(event)


sys.addaudithook(reject)
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE),str(Path.cwd()/"verification/deterministic")]
import b1_morelegacy as m
from b1_morelegacy import r,key,digest


def write(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(data.encode() if isinstance(data,str) else m.p.c.encode(data)+b"\n")
    return digest(path)


def child(path,argv,data):
    return dict(log=path.name,command=list(map(str,argv)),status=0,wall_s=0.2,peak_kib=20,
                log_sha256=write(path,data))


def generated(fresh):
    counts = dict.fromkeys(r.DENOM,6) if fresh else r.DENOM
    parts = {k:dict(planned=0,passed=0,native=0,complete_frozen=not fresh,records=[]) for k in r.GROUPS}
    records = []
    for f,n in counts.items():
        group = r.group(f)
        for i in range(n):
            seed = str(r.FRESH) if fresh else "123"
            row = dict(family=f,point=seed+":"+str(i),origin="draw",audited=3,wall_s=1)
            h = {name+"_sha256":key([f,i,name]) for name in ("source","structure","spec")}
            records.append(dict(h,seed=seed,index=str(i),kind="draw",family=f))
            row.update(h)
            if group=="scalar":
                row.update(body_class="annotated" if f=="loop" else "specification-only",
                           first=dict(caller=True,implementation=True))
                if f=="loop":
                    row["first"]["increment"]=True
            elif f=="guard":
                row.update(first=dict(caller=True,client=True),cut_class="assisted",body_class="assisted")
            else:
                row["automatic_client"] = f not in ("mini","dynamic","refarray")
            parts[group]["records"].append(row)
            for field in ("planned","passed","native"):
                parts[group][field] += 4 if field=="native" else 1
    data = dict(families=counts,planned=sum(counts.values()),complete_frozen=not fresh,parts=parts,
                totals=dict(passed=sum(counts.values()),native=sum(counts.values())*4),
                searches=dict(depth_first=210,coalesced=78,concurrent=21,exhaustive_concurrent=4,scheduled_histories=34))
    return data,records


class Tests(unittest.TestCase):
    def setUp(self):
        self.tmp = TemporaryDirectory(dir=HERE)
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.src = dict(commit="b"*40,tree="e"*40,files={"docs/LogicVersion.sha256":{"sha256":"1"*64}})
        self.review = "5"*64

    def test_shapes(self):
        self.assertEqual(len(m.NAMES),len(set(m.KEYS)))
        self.assertEqual(len(m.KEYS),24)
        self.assertFalse(set(m.KEYS)&set(m.p.KEYS))
        for name,h in m.PINNED.items():
            self.assertEqual(digest(r.ROOT/name),h)
        controls=m.control_names()
        self.assertEqual(sum(map(len,controls.values())),71)
        n,dynamic=0,0
        descriptors=set()
        inputs = {k:self.root/"synthetic"/k for k in m.PROOFS+m.CAMPAIGNS}
        for i,name in enumerate(m.NAMES):
            self.assertLessEqual(set(m.PREREQ[name]),set(m.NAMES[:i]))
            anchor, = m.recipe(self.root,name)
            steps = m.recipe(self.root,name,inputs)
            self.assertEqual(steps[0]["env"],anchor["env"])
            self.assertEqual(steps[0]["argv"][:len(anchor["argv"])],anchor["argv"])
            self.assertTrue(all(m.p.c.command_arg(flag) for flag in anchor["argv"]))
            n += len(steps)
            dynamic += steps[0]!=anchor
            descriptors.add(key([anchor["argv"],anchor["env"]]))
        self.assertEqual((n,dynamic,len(descriptors)),(32,16,24))
        old,controls,write_cost,read_cost = m.recipe(self.root,"aggregate",inputs)
        self.assertEqual(old["argv"][-2:],["--require-framework","--require-launch"])
        self.assertEqual(write_cost["argv"][-9:],old["argv"][5:14])
        self.assertEqual(read_cost["argv"][3],"check")
        self.assertEqual(m.recipe(self.root,m.PROOFS[-1])[0]["argv"][-1],"--boundaries")

    def test_family_and_counts(self):
        full,records=generated(False)
        fresh,_=generated(True)
        self.assertEqual(len(m.campaign_rows(full,records,False)),309)
        self.assertEqual(len(m.campaign_rows(fresh,records,True)),96)
        for field,bad in (("point","stale"),("family","queue"),("source_sha256",key("mutated")),
                          ("first",dict(caller=True)),("audited",0),("wall_s",float("nan"))):
            changed=deepcopy(full)
            changed["parts"]["scalar"]["records"][0][field]=bad
            with self.assertRaises(ValueError):
                m.campaign_rows(changed,records,False)
        fresh["parts"]["selected"]["records"].pop()
        with self.assertRaises(ValueError):
            m.campaign_rows(fresh,records,True)

    def test_bad_aggregation(self):
        row=dict(family="guard",point="edge-0",case=dict(n=0,k=1,shape=4),source_sha256=key("x"))
        manifest=[dict(row["case"],family="guard",kind="edge",index="0",source_sha256=key("x"))]
        self.assertTrue(r.coverage(manifest,[row])["full"])
        for rows in ([],[row,row],[dict(row,point="edge-1")],[dict(row,source_sha256=key("y"))]):
            self.assertFalse(r.coverage(manifest,rows)["full"])

    def test_modules(self):
        for fresh,target in ((False,2144),(True,678)):
            counts=dict.fromkeys(r.DENOM,6) if fresh else r.DENOM
            n=sum(sum(len(names.split()) for _,_,names in r.module_groups(f,False))*v
                  for f,v in counts.items())
            self.assertEqual(n,target)
        self.assertEqual(sum(sum(len(names.split()) for _,_,names in r.module_groups(f,True))*v
                             for f,v in r.DENOM.items()),856)
        line=f"Client\t{self.root}/Client.olean\t2\tInit Theseus.Declarations"
        r.inventory([line],self.root,["Client"])
        for lines in ([line,line],[line.replace("Theseus.","Provider.")],[line.replace("Client.olean","Alt.olean")]):
            with self.assertRaises(ValueError):
                r.inventory(lines,self.root,["Client"])

    def test_replay(self):
        folder=self.root/"synthetic"
        case=dict(family="branch",shape=3,n=1,k=0)
        base=folder/"000-branch"
        record=dict(stage="complete",after="pass",kind="draw",case=case,point="1:0",
                    sha256=write(base/"case.cpp","synthetic"))
        write(folder/"inputs.json",[["draw","1:0",case]])
        write(folder/"results.json",[record])
        write(base/"manifest.json",record)
        for n in ("Client","Audit"):
            write(base/"after"/(n+".lean"),"synthetic")
            write(base/"after"/(n+".olean"),"synthetic object")
        head,plan=r.inputs(folder,True)
        row,=plan
        files=r.products(folder,row,True)
        mods=files["modules"]
        out=self.root/"checked"
        graph_log="".join(f"{n}\t{out}/tmpabc/{n}.olean\t1\tInit\n" for n in mods)
        inv=child(out/"000-branch.inventory.log",["lean","--run",r.ROOT/r.INSPECT,*mods],graph_log)
        replay=child(out/"000-branch.kernel.log",["leanchecker","-v",*mods],"replaying Audit\nreplaying Client\n")
        graph,external=r.inventory(graph_log.splitlines(),out/"tmpabc",mods)
        item=dict(**row,**files,status="pass",stages=[inv,replay],graph=graph,external=external)
        summary=dict(**head,schema=1,mode="cases",complete=True,seconds=240,rss_mib=0,threads=1,failures=[],
                     lean_path=":".join(map(str,r.path_roots().values())),toolchain=r.LEAN,wall_s=3.4,
                     script_sha256=digest(r.ROOT/r.CHECKER),inspector_sha256=digest(r.ROOT/r.INSPECT),
                     selected=1,passed=1,rows=[item],module_count=2,case_imports=external)
        stdout="000-branch pass \n"+str(out/"summary.json")+"\n"
        def check():
            write(out/"summary.json",summary)
            return r.cases(out,folder,True,1,stdout)
        self.assertEqual(check()["modules"],2)
        replay["limit"]="time"
        with self.assertRaises(ValueError):
            check()
        del replay["limit"]
        write(base/"after/Audit.olean","replacement")
        with self.assertRaises(ValueError):
            check()

    def test_seed_and_controls(self):
        out=self.root/"launch"
        v=m.version(key("cli"),self.src)
        v.update(api="1"*64,lean="synthetic")
        index=[]
        mfest=[]
        results=[]
        for i,(family,probes) in enumerate(m.control_names().items()):
            case=dict(family=family,n=1,k=0,shape=4)
            folder=out/f"{i:03d}-{family}"
            rec=dict(versions=v,kind="draw",point="1:0",case=case,spec={"allowed":[10]},structure=family,
                     sha256=write(folder/"case.cpp","synthetic"),witnesses=1,native=[1]*4,stage="complete",
                     after="pass",controls=probes)
            write(folder/"manifest.json",rec)
            mfest.append(dict(case,seed="1",kind="draw",index="0",source_sha256=rec["sha256"],
                              spec_sha256=key(rec["spec"]),structure_sha256=m.p.c.digest(family.encode())))
            index.append(["draw","1:0",case])
            results.append(rec)
        write(out/"inputs.json",index)
        write(out/"results.json",results)
        write(out/"theseus","cli")
        def check():
            return m.launch(self.src,digest(out/"theseus"),out,mfest)
        for result in results:
            result["versions"]["cli"]=digest(out/"theseus")
            write(out/f"{results.index(result):03d}-{result['case']['family']}"/"manifest.json",result)
        write(out/"results.json",results)
        self.assertEqual(check()["controls"],71)
        results[0]["controls"].pop()
        write(out/"results.json",results)
        write(out/f"000-{results[0]['case']['family']}"/"manifest.json",results[0])
        with self.assertRaises(ValueError):
            check()

    def test_prior_identity(self):
        name=m.PROOFS[0]
        out=m.base(self.root,name)
        tmp=out/"tmp"/"theseus-proofs-example"
        tmp.mkdir(parents=True)
        (out/"regressions-0").mkdir()
        write(out/"000.log",str(tmp)+"\n")
        write(out/"commands.json",[])
        current=dict(observation=key("build"),endNs=8)
        reserved=dict(keys=["legacy/"+name],lane="serial",revision=self.src["commit"],
                      condition=None,policy=key("policy"))
        with patch.object(m,"reservation",return_value=reserved):
            job=m.bind(self.root,self.src,name)
            record=dict(schema=m.SCHEMA,command=key(job),stage=name,review=self.review,
                        revision=self.src["commit"],tree=self.src["tree"],build=current["observation"],
                        exit=0,startNs=10,endNs=12,result=dict(cases=96),artifacts=key(m.inventory(out,name)))
            stamp=write(out/"receipt.json",record)
            protected=dict(record,observation=stamp,status="checked-observations")
            verify=lambda:m.predecessor(self.root,self.src,self.review,current,name,protected,13)
            self.assertEqual(verify(),record)
            self.assertEqual(m.generated(out,name),tmp)
            write(out/"000.log","/unrelated/input\n")
            with self.assertRaises(ValueError):
                verify()
            with self.assertRaises(ValueError):
                m.generated(out,name)


    def test_generated_join(self):
        out=self.root/"checked"
        work=out/"root"
        obj=work/"GeneratedAudit.olean"
        src=work/"GeneratedAudit.lean"
        write(src,"import Init\nimport Program\n")
        write(obj,"opaque synthetic object")
        rep=dict(modules=["Program"],files=dict(Program=dict(olean_sha256=write(work/"Program.olean","demo"))))
        write(out/"summary.json",{})
        log="".join(f"{k}\t{path}\n" for k,path in
                    [("Init",r.path_roots()["system"]/"Init.olean"),("Program",work/"Program.olean"),
                     ("GeneratedAudit",obj)])
        check=child(out/"fresh.log",["leanchecker","--fresh","-v","GeneratedAudit"],
                    "replaying GeneratedAudit with --fresh\n")
        steps=[child(out/"compile.log",["lean","-j1","-R",work,"-o",obj,src],""),
               child(out/"closure.log",["lean","--run",r.ROOT/r.INSPECT,"--closure","GeneratedAudit"],log),check]
        verify=lambda:r.fresh_root(out,rep,{"Init"},["GeneratedAudit","Init","Program"],steps)
        self.assertEqual(verify(),(digest(src),digest(obj)))
        check["command"].remove("--fresh")
        with self.assertRaises(ValueError):
            verify()
        check["command"].insert(1,"--fresh")
        write(work/"Program.olean","new")
        with self.assertRaises(ValueError):
            verify()

    def test_record(self):
        # Never touch an actual manifest, original build or checkout metadata.
        srcdir=self.root/"synthetic-src"
        name=m.GEN
        build=dict(phase="synthetic")
        cli=write(self.root/m.b.OUTPUT/"theseus","synthetic")
        write(srcdir/m.b.CLI,"synthetic")
        pin=write(srcdir/r.MANIFEST,"synthetic")
        current=dict(observation="1"*64,schema=m.b.SCHEMA,status="checked-observations",
                     endNs=1,command=key(build),revision=self.src["commit"],tree=self.src["tree"],
                     review=self.review,result=dict(cli_sha256=cli))
        reserved=dict(keys=["legacy/"+name],lane="serial",revision=self.src["commit"],
                      condition=None,policy=key("policy"))
        with patch.object(m,"ROOT",srcdir),patch.object(m,"sources"),patch.object(m,"reservation",return_value=reserved),\
             patch.object(m.b,"bind",return_value=build),patch.object(m.b,"reservation"),\
             patch.object(r,"PIN",pin),patch.object(r,"manifest",return_value=[None]*309):
            job=m.bind(self.root,self.src,name)
            steps=m.dispatch(self.root,self.src,job,self.review,current,{},5)
            folder=m.base(self.root,name)
            (folder/"tmp").mkdir(parents=True)
            logs=["","","".join(f"{f} generator, shrinker, diversity and replay passed\n" for f in r.DENOM),
                  "309 inputs, 308 sources, 138 family shapes\n"]
            commands=[]
            for i,(step,log) in enumerate(zip(steps,logs,strict=True)):
                (folder/f"regressions-{i}").mkdir()
                commands.append(dict(step,startNs=6+i,endNs=7+i,userUs=1,systemUs=0,peakKiB=20,
                                     exit=0,sha256=write(folder/step["log"],log)))
            write(folder/"commands.json",commands)
            inspect=lambda:m.supervisor(self.root,self.src,job,self.review,current,{},5,11)
            data=inspect()
            stamp=dict(command=key(job),startNs=5,endNs=11,exit=0,sha256=write(folder/"receipt.json",data))
            view=m.check(self.root,self.src,job,self.review,stamp,current,{})
            self.assertEqual(view["costs"]["childrenNs"],4)
            self.assertFalse(view["acceptance"])
            commands[2]["argv"].remove("--check")
            write(folder/"commands.json",commands)
            with self.assertRaises(ValueError):
                inspect()


if __name__=="__main__":
    unittest.main()
