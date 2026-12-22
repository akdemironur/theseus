"""Static public recipe checks and invented transcripts. Never invoke a generator or a prover."""
from itertools import product
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch


def deny(event,_):
    if event.startswith(("subprocess.","os.system","os.exec","os.spawn","os.fork","os.posix_spawn","socket.")):
        raise AssertionError(event)


if __name__=="__main__":
    sys.addaudithook(deny)
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_modes as b
import b1_modegate as gate
from b1_modes import composition as cp,lowering as lo,incremental as inc


def gate_preview(q):
    """Invent public domain values, not seed output."""
    out=HERE/"synthetic"
    settings=b.environment(out)
    pairs=[(i%4,2+i%19,i%9 if q is cp else 1+i%7) for i in range(q.SAMPLE_COUNT)]
    child=[(3,2,1)]
    logs=["","".join("%d %d %d\n"%v for v in pairs),"".join("%d %d %d\n"%v for v in child)]
    steps=[]
    for kind,verb,args,n in [("check","check",[],4096),("diversity","draw",[],q.SAMPLE_COUNT),
                             ("shrink","shrink",q.SHRINK,None)]:
        name=q.MODE+"-"+kind
        env=dict(settings,EPHYRA_REGRESSIONS_DIR=str(out/("regressions-"+name)))
        if n:
            env.update(EPHYRA_SEED=str(q.SEED),EPHYRA_TESTS=str(n))
        steps.append(dict(label=name,env=env,argv=list(map(str,[b.GEN,verb,q.FAMILY,*args]))))
    return gate.validate_mode(b,out,q,steps,logs)


def simulate(q,index,mutate=None):
    value=q.EDGES[index]
    with TemporaryDirectory() as tmp:
        folder=Path(tmp).resolve()
        anchor=dict(env=dict(LEAN_PATH="forbidden"),argv=[str(b.LAKE),"env","printenv","LEAN_PATH"])
        def acquire(step,out,err):
            tag=step["name"].removeprefix("000-")
            cwd=Path(step["cwd"])
            argv=step["argv"]
            status,diagnostic=0,""
            if tag=="resolver":
                text=b.SEARCH+"\n"
            elif tag in ("write","prior-write","read","prior-read"):
                origin=argv[argv.index("--name")+1]
                text=b.ACK.replace(b.ORIGIN,origin)
                if tag.endswith("write"):
                    data={f:(cwd/f).read_bytes() for f in ["case.cpp",*getattr(q,"LOCAL",())]}
                    code=b.translated_prefix(q,data,origin)+'-- "case.cpp:" "d0" LValueToRValue .lvalue .prvalue nonThrowing :=\n'
                    if "--declarations" in argv:
                        code+="def Campaign.program_declarations : Theseus.Declarations Campaign.program :=\n"
                    if mutate=="drop-origin":
                        code=code.replace("def Campaign.program_declarations","def missing")
                    if mutate=="stale" and tag=="prior-write":
                        code=code.replace("Campaign.prior","Campaign.program")
                    (cwd/"Program.lean").write_text(code)
            elif tag in q.CHECKS:
                status,diagnostic,text=1,b.STALE,""
                if mutate==tag:
                    status,diagnostic=0,""
            elif tag in q.ORDER:
                Path(argv[-2]).write_text("test artifact "+tag)
                namespace,names=q.REPORTS.get(tag,("",[]))
                text="".join(f"'{namespace}.{n}' depends on axioms: [propext]\n" for n in names)
                if tag==mutate:
                    text=text.split("\n",1)[1]
            else:
                z,=q.oracle(value)["allowed"]
                if mutate==tag:
                    z+=1
                text={"fixed":f"ok {z}\n","all":f"complete\nok {z}\n","native":f"{z}\n"*4}[tag]
            out.write(text.encode())
            err.write(diagnostic.encode())
            return dict(exit=status,userUs=1,systemUs=1,peakKiB=64)
        with patch.object(b,"coordinates",return_value=[("edge-"+str(index),value)]), \
             patch.object(lo,"typed",return_value=lo.PREVIEW) as projection:
            writer=b.Trace(folder,anchor,1,invoke=acquire,clock=iter(range(2,200)).__next__)
            made=b.generate(writer,q,"boundaries",None)
            files=writer.finish()
            (folder/"receipt.json").write_text("{}")
            if mutate=="prior-source":
                (folder/"work-000/prior/case.cpp").write_text(inc.cpp(value))
            reader=b.Trace(folder,anchor,1,record={"events":writer.events})
            seen=b.generate(reader,q,"boundaries",None)
            b.same(made,seen,"regenerated report")
            b.same(files,reader.finish(),"reconstructed files")
            b.same(projection.call_count,2 if q is lo else 0,"project typed input once per stage")
        return made[0],{e["name"].removeprefix("000-"):e for e in writer.events}


class Modes(unittest.TestCase):
    def test_registration(self):
        data=json.loads((HERE/"matrix/plan.json").read_text())
        registry=gate.complete(b,data)
        self.assertEqual(list(b.PROFILES),list(registry))
        self.assertFalse(b.unresolved(data))
        self.assertEqual(len({k for m in registry for k in b.keys(m)}),80)
        self.assertEqual(len({q.SEED for q in b.PROFILES.values()}),16)
        for q in (cp,lo,inc):
            self.assertEqual(registry[q.MODE]["kind"],"source" if q is lo else "proof")
            self.assertEqual(set(q.ORDER),set(b.replay.TARGETS[q.FAMILY].split()))
            self.assertTrue(set(q.FILES)<=set(b.inputs()))
            for f in q.FILES:
                self.assertTrue((HERE/Path(f).name if f==q.SELF else Path(f)).is_file(),f)
            for x in ((True,2,1),(4,3,0),(0,5,9),(2,-1,1)):
                with self.assertRaises(ValueError):
                    q.domain(x)
            with self.assertRaises(ValueError):
                q.diversity(q.EDGES[:1])
        data["modes"]["lowering"]="proof"
        with self.assertRaises(ValueError):
            b.catalog(data)

    def test_gate(self):
        for q in (cp,lo,inc):
            preview=gate_preview(q)
            self.assertGreaterEqual(preview["uniqueSources"],16)
            for edge,v in zip(preview["boundaries"],q.EDGES,strict=True):
                self.assertEqual(edge["coordinates"],v)
                self.assertEqual(edge["source"],b.digest(q.generate(v)[1].encode()))
                self.assertEqual(set(edge["roles"]),set(q.ORDER)-({"Program","Facts"} if q is inc else {"Program"}))
                if q is inc:
                    self.assertEqual(edge["previous"],dict(role="Facts",name="Campaign.prior",
                                                            source=b.digest(inc.cpp(v,True).encode())))
                if q is lo:
                    self.assertEqual(edge["projection"]["typed"],lo.TYPED)
        with patch.object(lo,"PREVIEW",lo.PREVIEW+" "):
            with self.assertRaises(ValueError):
                gate_preview(lo)
        with patch.object(inc,"PREVIOUS","Body"):
            with self.assertRaises(ValueError):
                gate_preview(inc)

    def test_arms(self):
        for q in (cp,lo,inc):
            for i,v in enumerate(q.EDGES):
                with self.subTest(mode=q.MODE,index=i):
                    result,steps=simulate(q,i)
                    self.assertEqual(result["controls"],q.CHECKS)
                    self.assertEqual(set(result["reports"]),set(q.REPORTS))
                    self.assertEqual(set(result["imports"]),set(q.ORDER))
                    self.assertEqual(result["observations"]["native"],q.oracle(v)["allowed"]*4)
                    self.assertEqual([x for x in steps if x in q.ORDER],list(q.ORDER))
                    args=steps["write"]["argv"]
                    if q is inc:
                        self.assertEqual(steps["prior-write"]["argv"][-2:],["Campaign.prior","--write"])
                        self.assertEqual(steps["cross-revision"]["argv"][-1],"Campaign.prior")
                        self.assertEqual(steps["cross-revision"]["exit"],1)
                        self.assertLess(steps["prior-read"]["endNs"],steps["write"]["startNs"])
                        self.assertEqual(set(result["imports"]["Facts"]),{"Init","Theseus.Syntax"})
                        self.assertIn("Facts",result["imports"]["Body"])
                        self.assertNotIn("Program",result["imports"]["Body"])
                    elif q is lo:
                        self.assertEqual(args[-4:],["--link",lo.HEADER,"--declarations","--write"])
                        self.assertNotIn("--declarations",steps["all"]["argv"])
                        self.assertIn("Theseus.Declarations",result["imports"]["Program"])
                        self.assertNotIn("Program",result["imports"]["Facts"])
                    else:
                        self.assertEqual(args[-5:],["--link",cp.HEADER,"--include","examples/library","--write"])
                        self.assertEqual(steps["native"]["argv"][-1],"-Iexamples/library")
                        self.assertEqual([steps[k]["exit"] for k in cp.STALE_LABELS],[1]*3)

    def test_controls(self):
        for q,tag in [(inc,"stale"),(inc,"prior-source"),(inc,"cross-revision"),(inc,"Audit"),(inc,"prior-stale-source"),
                      (lo,"drop-origin"),(lo,"stale-key"),(lo,"Body"),(cp,"stale-owner"),(cp,"Link"),(cp,"native")]:
            with self.subTest(mode=q.MODE,control=tag),self.assertRaises(ValueError):
                simulate(q,0,tag)
        with self.assertRaises(ValueError):
            lo.generate(lo.EDGES[0],lo.PREVIEW+" ")
        bad=SimpleNamespace(run=lambda *args:"unreviewed\n")
        with self.assertRaisesRegex(ValueError,"clang identity"):
            lo.typed(bad)

    def test_typed_acquisition(self):
        # Isolate the tree receipt flow using invented nodes and a minimal parser.
        import copy
        loop={"inner":[{}, {}, {"inner":[{"inner":[{"kind":"DeclRefExpr"}]}]}, {},
                       {"inner":[{},{"inner":[{},{"kind":"ContinueStmt"}]}]}]}
        root={"inner":[{},{"inner":[{},{"inner":[{},loop]}]}]}
        class Typed:
            nodes={"test":True}
            def __init__(self,tmp):
                self.tree=tmp
            def lean(self):
                loop=self.tree["inner"][1]["inner"][1]["inner"][1]
                if loop["inner"][4]["inner"][1]["inner"][1]["kind"]=="BreakStmt":
                    raise ValueError("unsupported node BreakStmt")
                if loop["inner"][2]["inner"][0].get("kind")=="DeclRefExpr":
                    raise ValueError("unsupported node DeclRefExpr")
                return lo.PREVIEW
        projection=dict(CLANG="compiler",PIN="invented",LOOPS=Path(lo.HEADER),HERE=Path(lo.BASE),Typed=Typed,
                        INPUTS={Path(f):b.digest(Path(f).read_bytes()) for f in lo.LOCAL},
                        NORMALIZED={"LowerTyped.lean":lo.TYPED,
                                    "nodes.json":b.digest((json.dumps(Typed.nodes,indent=2)+"\n").encode())})
        def run(tag,argv):
            if tag=="clang-version":
                self.assertEqual(argv,["compiler","--version"])
                return "invented\n"
            self.assertEqual(tag,"typed-tree")
            self.assertIn("-ast-dump=json",argv)
            return json.dumps(copy.deepcopy(root))
        files={}
        trace=SimpleNamespace(folder=HERE,run=run,material=files.__setitem__,put=files.__setitem__)
        with patch("runpy.run_path",return_value=projection):
            self.assertEqual(lo.typed(trace),lo.PREVIEW)
            self.assertEqual(sorted(p.name for p in files),
                             ["missing-cast.json","nodes.json","typed.lean","unsupported-node.json"])
            projection["NORMALIZED"]["nodes.json"]="a"*64
            with self.assertRaisesRegex(ValueError,"typed projection"):
                lo.typed(trace)


    def test_model(self):
        for v in product(range(4),range(2,21),range(1,8)):
            s,n,k=v
            row=inc.oracle(v)
            self.assertEqual(row["previousAnswer"]+1,2*(n+k+int(s>=2)))
            self.assertEqual(row["allowed"],[row["previousAnswer"]+1])
            self.assertEqual(row["changed"],[2 if s>=2 else 1])
            row=lo.oracle(v)
            arg,=row["inputs"]
            if row["operation"]=="sum":
                expected=next((n for n in (0,2,5,9,14) if n>=arg),14)
            else:
                expected=arg if arg in (0,2,3,4,5) else 6
            self.assertEqual(row["allowed"],[expected])
        for v in product(range(4),(0,230),range(9)):
            s,n,k=v
            row=cp.oracle(v)
            self.assertEqual(row["allowed"],[n+k+1 if s%2 else n])
            self.assertEqual(row["receiver"],"second" if s%2 else "first")
            self.assertEqual(row["inputs"],[n+k,n] if s>=2 else [n+k])
            self.assertTrue(0<=row["allowed"][0]<249)


if __name__=="__main__":
    unittest.main()
