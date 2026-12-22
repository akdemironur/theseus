"""Process-free checks for the two public for-loop comparison readers."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


def deny(event, args):
    if event in ("subprocess.Popen","os.exec","os.fork","os.system","os.posix_spawn","socket.connect"):
        raise AssertionError("unexpected process or connection")


if __name__=="__main__":
    sys.addaudithook(deny)

HERE = Path(__file__).resolve().parent
BASE = Path.cwd()/"verification/deterministic"
sys.path[:0] = [str(HERE),str(BASE)]
import b1_binding
import b1_lowering
import b1_for as v
from b1_for import q

SYSTEM = dict(roots=["/fake"],tools={"lean":{"path":"/bin/lean"},"checker":{"path":"/bin/leanchecker"},
                                      "clang":{"path":v.CLANG}})
SRC = dict(commit="a"*40)
MATRIX = json.loads((BASE/"matrix/plan.json").read_text())
ROWS = b1_binding.runner,b1_lowering.runner


def logs(reader,s,texts):
    lines = ["'"+r+"' depends on axioms: [propext, Quot.sound]" for r in reader.roots(s)]
    lines += ["matched "+reader.target(s)]
    lines += [f"projected {m} declarations=3 imports=2 bodies=2 occurrences=31" for m in texts if m!=q.FINAL]
    lines += ["checked "+" ".join(s[k] for k in ("row","case","arm"))]
    return {q.FINAL:"\n".join(lines)+"\n"}


class Control(unittest.TestCase):
    def setUp(self):
        self.root=Path(self.enterContext(tempfile.TemporaryDirectory(dir=HERE if HERE.is_relative_to("/tmp") else None)))

    def test_policy(self):
        for runner in ROWS:
            slots=runner.base_slots(MATRIX)
            self.assertEqual([(s["case"],s["arm"]) for s in slots.values()],
                             [(site,arm) for site in q.SITES for arm in q.ARMS[runner.ROW]])
            self.assertEqual(len(slots),4)
            def project(routes=None,data=slots,matrix=MATRIX):
                return runner.proposals(self.root,SRC,data,routes,matrix,SYSTEM)
            jobs,missing=project()
            self.assertFalse(missing)
            self.assertEqual(len({j["output"] for j in jobs.values()}),4)
            routes={}
            for i,(k,j) in enumerate(jobs.items()):
                tag=j["output"]
                self.assertEqual(j["keys"],[k])
                self.assertEqual(j["argv"][-1],str(self.root/tag/tag/(q.OP+".lean")))
                routes[k]=dict(ordinal=0,wave=i+1,output=tag,command=v.key(j))
            self.assertEqual(project(routes),(jobs,{}))
            first,second,*_=routes
            for bad in [dict(wave=2),dict(command=routes[second]["command"]),dict(ordinal=1)]:
                with self.assertRaises(ValueError):
                    project({**routes,first:dict(routes[first],**bad)})
            with self.assertRaises(ValueError):
                project(data=dict(reversed(list(slots.items()))))
            with self.assertRaises(ValueError):
                project(data={**slots,first:dict(slots[first],trial=2)})
            policy=deepcopy(MATRIX)
            next(row for row in policy["rows"] if row["id"]==runner.ROW)["extra"]=1
            with self.assertRaises(ValueError):
                project(matrix=policy)
            jobs,missing=project(data={**slots,"slot/t":dict(slots[first],protocol="paired")})
            self.assertEqual((len(jobs),list(missing)),(4,["slot/t"]))

    def test_cut_and_reader(self):
        project=self.root/"projection"
        project.mkdir()
        for m in v.GENERATED:
            (project/(m+".lean")).write_text("import "+v.GENERATED[m]+"\n")
        pins={m+".lean":v.digest(project/(m+".lean")) for m in v.GENERATED}
        for ctl in ROWS:
            a=ctl.inner
            slots=list(a.base_slots(MATRIX).values())
            sources=set(a.sources(slots))
            self.assertTrue({a.front,q.SELF,v.SELF,*v.SOURCES}<=sources)
            self.assertFalse(any(Path(f).is_absolute() for f in sources))
            goals={}
            for s in slots:
                with self.subTest(arm=s["arm"],case=s["case"]):
                    texts,case,files=a.recipe(self.root/"inner",s,a.support())
                    root=texts[q.OP]
                    goal=root.split("def Goal : Prop := ")[1].split("\ntheorem verified")[0]
                    self.assertEqual(goals.setdefault(s["case"],goal),goal)
                    self.assertEqual((list(a.controls(s)),list(a.endpoints(s))),(s["controls"],s["replay"]))
                    self.assertFalse(any("sorry" in txt or "native_decide" in txt for txt in texts.values()))
                    self.assertTrue(all(q.NS in txt for txt in texts.values()))
                    self.assertNotIn("pp.width",texts[q.FINAL])
                    if s["row"]=="binding":
                        self.assertEqual("def native " in root,s["arm"]=="selection-reader")
                        self.assertEqual("def typed " in root,s["arm"]=="lowering-reader")
                        self.assertIn("Occurrence.At",root)
                        self.assertEqual("theorem staleLayout" in texts[q.BAD],s["case"]=="for-find")
                    else:
                        self.assertEqual("Certificate" in root,s["arm"]=="checked-certificate")
                        self.assertIn("Entry.simulate",root)
                        self.assertIn("Entry.partialPost",root)
                        self.assertIn("continue_once",texts[q.EVIDENCE])
                        self.assertNotIn("(start d.fn start)",texts[q.EVIDENCE])
                        self.assertIn("noIncrementAfterReturn",texts[q.BAD])
                        self.assertIn("Passage.stores.sameScopes",texts[q.BAD])
                        self.assertEqual(texts[q.BAD].count("Passage.stores.induction"),2)
                        for root in ("actualRetest","naiveRetest"):
                            self.assertIn("set_option maxRecDepth 8192 in\ntheorem "+root,texts[q.BAD])
                    generated=logs(a,s,texts)
                    obs=a.reports(case,s,texts,generated)
                    self.assertIn(q.OP,obs["positive"])
                    self.assertTrue({q.BAD,q.FINAL}<=set(obs["downstream"]))
                    for bad in [generated[q.FINAL].replace("matched ","matched bad."),
                                generated[q.FINAL].replace("propext","sorryAx"),
                                generated[q.FINAL].split("\n",1)[1],
                                generated[q.FINAL].replace("checked ","checked wrong "),
                                generated[q.FINAL].replace("bodies=2","bodies=4")]:
                        with self.assertRaises(ValueError):
                            a.reports(case,s,texts,{q.FINAL:bad})
                    with self.assertRaises(ValueError):
                        a.reports(case,s,texts,{**generated,q.OP:"warning"})
                    raw=dict(wholeFiles={f:3 for f in files},translated={},
                             generated={m:v.p.n.lex(txt,".lean") for m,txt in texts.items()},
                             generatedBytes={m:100 for m in texts})
                    with patch.dict(v.NORMAL,pins):
                        bill=a.prices(case,s,texts,raw)
                        self.assertEqual(bill["allTokens"],sum(bill["tokens"].values()))
                        self.assertEqual(bill["tokens"]["nativeSource"],6)
                        self.assertEqual(list(bill["matrixViews"]),v.MODES[s["row"]])
                        self.assertEqual(bill["throughInput"][-1],q.OP)
                        self.assertNotIn(str(self.root),json.dumps(bill))
                        raw["generated"][q.OP]-=1
                        with self.assertRaises(ValueError):
                            a.prices(case,s,texts,raw)
            self.assertNotEqual(*goals.values())

    def test_charges(self):
        job={"output":"x"}
        info=dict(startNs=5,endNs=31,userUs=3,systemUs=4,peakKiB=8,exit=0)
        inner=dict(startNs=32,endNs=70,command=v.key(job))
        costs=dict(durationNs=38,otherNs=3,stages=dict(replay=dict(wallNs=35)))
        proof=dict(elapsed=costs,prices={},projections={},endpoints={},controls={},observed={},missingRoles=[])
        def receipt(**change):
            return v.price_slot("binding",job,info,{},proof,{},"pin",dict(inner,**change),1,78)
        data=receipt()
        self.assertEqual(data["elapsed"]["durationNs"],77)
        self.assertEqual(data["elapsed"]["otherNs"],16)
        self.assertEqual(data["elapsed"]["stages"]["translation"]["wallNs"],26)
        for bad in [dict(command="other"),dict(startNs=30,endNs=68),dict(endNs=69)]:
            with self.assertRaises(ValueError):
                receipt(**bad)
        costs["otherNs"]=1
        with self.assertRaises(ValueError):
            receipt()

    def test_owner(self):
        folder=self.root/"row"
        (folder/"projection").mkdir(parents=True)
        log=folder/"project.log"
        log.write_text("")
        manifest=folder/"projection/manifest.json"
        manifest.write_text("{}")
        row=ROWS[0]
        stamp=dict(startNs=3,endNs=23,userUs=1,systemUs=1,peakKiB=2,exit=0)
        with patch.object(v,"verified_projection",return_value={}) as read:
            def inspect(**updates):
                return row.inspect(folder,{}, {},dict(stamp,**updates),2,24)
            owner=inspect()["owner"]
            read.assert_called_once_with(folder,{},{},20)
            self.assertEqual(owner["command"],[sys.executable,"-IB",v.DRIVER,str(folder/"projection")])
            self.assertEqual(owner["after"],v.digest(manifest))
            self.assertNotIn("--orders",owner["command"])
            step=v.projection_step(folder)
            self.assertEqual(Path(step["env"]["PATH"].split(":")[0])/"lake",
                             Path(v.p.n.environment()["tools"]["lake"]["path"]))
            for change in [dict(exit=1),dict(peakKiB=0),dict(startNs=1),dict(endNs=25),dict(extra=1)]:
                with self.assertRaises(ValueError):
                    inspect(**change)
            log.write_text("unexpected warning")
            with self.assertRaises(ValueError):
                inspect()

    def test_projection(self):
        # The only files we create are synthetic. In particular, neither the real
        # compiler projection nor its Typed implementation executes here.
        def node(kind,*children):
            return dict(kind=kind,inner=list(children))
        def fun(index):
            test=node("test",node("ImplicitCastExpr",node("DeclRefExpr")))
            body=node("body",{},node("if",{},node("ContinueStmt")))
            loop=node("for",{},{},test,{},body)
            return dict(name=["for_sum","for_find"][index],
                        inner=[{},node("block",*([{}]*(1-index)),loop)])
        tree=node("TranslationUnitDecl",{"isImplicit":True},{},fun(0),fun(1))
        class Typed:
            nodes=[dict(site="synthetic")]
            def __init__(self,source):
                self.source=source
            def lean(self):
                for i,f in enumerate(self.source["inner"][2:]):
                    body=f["inner"][1]["inner"][1-i]["inner"]
                    if body[2]["inner"][0]["kind"]!="ImplicitCastExpr":
                        raise ValueError("unsupported node DeclRefExpr, expected ImplicitCastExpr")
                    if body[4]["inner"][1]["inner"][1]["kind"]!="ContinueStmt":
                        raise ValueError("unsupported node BreakStmt, expected ContinueStmt")
                return "synthetic projection"
        project=self.root/"projection"
        project.mkdir()
        cmds=v.inputs(project)
        self.assertEqual(list(cmds),["version","dump.json","import","fresh"])
        self.assertEqual(cmds["import"],cmds["fresh"]+["--write"])
        tools={v.CLANG:"0"*64,v.CLI:"1"*64}
        def write(name,value):
            (project/name).write_text(value if type(value) is str else json.dumps(value))
        def manifest():
            raw={p.name:dict(bytes=p.stat().st_size,sha256=v.digest(p)) for p in project.iterdir()
                 if p.name!="manifest.json"}
            write("manifest.json",dict(schema="theseus.lower/v1",version=v.VERSION,files=raw,
                                       inputs={**v.SOURCES,**tools}))
        def check(site="for-find",span=20):
            manifest()
            return v.verified_projection(self.root,dict(case=site),tools,span)
        rows=[dict(argv=values,elapsed_ns=4,exit=0) for values in cmds.values()]
        write("commands.json",rows)
        write("version",v.VERSION+"\n")
        write("dump.json",tree)
        write("nodes.json",Typed.nodes)
        write("LowerTyped.lean",Typed(tree).lean())
        write("LowerSource.lean","synthetic program")
        for name in cmds:
            write(name+".stderr","")
        write("dump.json.stderr",f"{v.ROOT/v.HEADER}:1:9: warning: #pragma once in main file "
              "[-Wpragma-once-outside-header]\n    1 | #pragma once\n      |         ^\n1 warning generated.\n")
        for name in ("import","fresh"):
            write(name,f"Checked {v.HEADER} as Theseus.Tests.Lowering.program in {project/'LowerSource.lean'}\n")
        for kind in ("unsupported-node","missing-cast"):
            write(kind+".json",v.observed(tree,"for-sum",kind,Typed))
        pin={f:v.digest(project/f) for f in v.NORMAL}
        with patch.object(v,"parser",return_value=Typed),patch.dict(v.NORMAL,pin):
            for i,site in enumerate(q.SITES):
                response=check(site)
                self.assertEqual(response["controls"]["missing-cast"]["path"],[1,1-i,2,0])
                self.assertEqual(response["controls"]["unsupported-node"]["path"],[1,1-i,4,1,1])
            with self.assertRaises(ValueError):
                check(span=15)
            for file,mutation in [
                    ("commands.json",[*rows[:-1],rows[-2]]),("commands.json",list(reversed(rows))),
                    ("commands.json",rows[:-1]),("commands.json",[dict(rows[0],elapsed_ns=-1),*rows[1:]]),
                    ("missing-cast.json",{}),("LowerSource.lean","stale"),("fresh",""),
                    ("dump.json.stderr",""),("dump.json.stderr","extra warning"),("fresh.stderr","diagnostic"),("version","different version"),("nodes.json",[])]:
                content=(project/file).read_text()
                write(file,mutation)
                with self.subTest(file=file),self.assertRaises(ValueError):
                    check()
                write(file,content)
            tree["inner"][-1]["name"]="for_sum"
            write("dump.json",tree)
            with self.assertRaises(ValueError):
                check()
            write("other","")
            with self.assertRaises(ValueError):
                check()


if __name__=="__main__":
    unittest.main()
