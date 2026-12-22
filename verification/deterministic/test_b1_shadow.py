"""Public policy and fabricated ledgers only. No tools, proofs or existing pilot outputs."""
from copy import deepcopy
from pathlib import Path
import json
import sys
import tempfile
import unittest
from unittest.mock import patch


def deny(event,_):
    if event in ("subprocess.Popen","os.fork","os.exec","os.posix_spawn","socket.connect","os.system"):
        raise AssertionError("process or network attempt")


if __name__=="__main__":
    sys.addaudithook(deny)
HERE = Path(__file__).resolve().parent
V = Path.cwd()/"verification/deterministic"
sys.path[:0] = [str(HERE),str(V)]
import b1_shadow as b
from b1_shadow import v,occ,key,cov

PILOT = b.pilot
REF = "Theseus.Framework.Reference"
MATRIX = json.loads((V/"matrix/plan.json").read_text())
CONTROL = dict(controls=["mismatched-imports","changed-body","stale-policy","sibling-leak",
                         "shadowed-payload","forbidden-edge","missing-required"],
               changedAcceptedByKernel=True,invalidRejectedInIsolation=True,
               duplicate=[v.PROVIDER,"skip-duplicate"],mismatchedImports=v.direct("Client"),
               skipped=[["probeUnsafe","skip-unsafe"],["probePartial","skip-partial"]])


def put(path,raw=b"placeholder"):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(raw)
    return b.digest(path)


def pair(root,arm):
    def part(name,path,kind=False):
        files = [str(path)]
        if kind:
            files += [str(path)+s for s in (".server",".private")]
        return dict(effective=dict(module=name,importAll=True,isExported=False,isMeta=False),
                    constants=12,entries=1,module=kind,files=files,imports=[])
    init = b.prefix()/"lib/lean/Init.olean"
    parts = [part("Init",init,True),part("Program",b.stage(root)/"Program.olean"),
             part(REF,b.roots(root)[-2]/"Theseus/Framework/Reference.olean")]
    def report(role):
        roots,nodes = [],[]
        used = {}
        for i,n in enumerate(v.ROOTS[role]):
            required,blocked = v.POLICY.get(n,([],[]))
            used.update(dict.fromkeys(required))
            kind = "definition" if n==v.SPEC else "theorem"
            nodes.append([n,role,kind,[*required,"propext"]])
            roots.append(dict(index=i,name=n,kind=kind,disposition="checked",required=required,
                              forbidden=blocked+v.EXCLUDED,closure=len(required)+2,axioms=["propext"]))
        nodes.append(["propext","Init","axiom",[]])
        origins = [["Init",0,"propext","axiom","imported"]]
        for index,n in enumerate(used):
            m = "Program" if n=="Campaign.program" else REF
            nodes.append([n,m,"definition",[]])
            origins.append([m,index,n,"definition","imported"])
        origins.append([REF,11,"propext","axiom","import-duplicate"])
        return dict(arm=arm,role=role,roots=roots,nodes=nodes,origins=origins,imports=v.direct(),
                    file=str(b.stage(root)/(role+".olean")),parts=deepcopy(parts),
                    localDuplicates=[[v.FIT,True]],eligibility_ns=5,ns=dict.fromkeys(occ.CLOCKS,2),
                    newBase=role=="Body" or arm!="immutable-base",
                    cacheHits=2 if role=="Facts" and arm=="shared-graph" else 0)
    return [report(role) for role in ("Body","Facts")]


class Trial(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory(dir=HERE if HERE!=V else None))).resolve()
        self.src = dict(commit="a"*40,files={})
        self.pin = "7"*64
        self.slots = b.selection(MATRIX)
        self.enterContext(patch.object(cov,"policies",return_value=(None,MATRIX,None)))
        self.enterContext(patch.object(b,"sources"))
        self.enterContext(patch.object(b,"prefix",return_value=self.root/"toolchain"))
        self.commands = b.jobs(self.root,self.src,self.slots)
        self.before = []
        self.clock = iter(range(1000,100000,200)).__next__
        trial = b.trial(self.root)
        put(trial/"lock")
        put(b.prefix()/"bin/lean")
        files = {}
        for name in [*v.STAGE,"Link","Witness","Audit"]:
            path = trial/"fresh/checked/root"/(name+".olean")
            files[name] = dict(olean_sha256=put(path,name.encode()))
        for row in pair(self.root,"isolated")[0]["parts"]:
            if row["effective"]["module"]!="Program":
                for path in row["files"]:
                    put(Path(path))
        self.identity = dict(files=files,pilot=key("authenticated trial"))
        self.enterContext(patch.object(b,"pilot",return_value=(self.identity,lambda: None)))
        self.enterContext(patch.object(b.o,"evidence",return_value=dict(check="a")))
        stamp = put(self.root/b.o.CHECK/"receipt.json",cov.encode(dict(evidence=dict(check="a"))))
        self.a5 = [dict(sha256="1"*64,endNs=10),dict(sha256=stamp,endNs=20)]

    def invoke(self,spec,out,err):
        tag = spec["name"]
        rows = ([CONTROL] if tag=="controls" else [b.witness(self.root)] if tag=="guard"
                else pair(self.root,tag))
        for row in rows:
            out.write(cov.encode(row)+b"\n")
        return dict(exit=0,userUs=11,systemUs=4,peakKiB=123)

    def run_one(self,invoke=None):
        self.before.append(b.produce(self.root,self.src,self.commands,self.pin,self.a5,self.before,
                                    len(self.before),invoke or self.invoke,ceiling=1,clock=self.clock))

    def complete(self):
        for _ in b.LABELS:
            self.run_one()

    def read(self):
        return b.check(self.root,self.src,self.commands,self.pin,self.a5,self.before,ceiling=1)

    def test_policies(self):
        for path,sha in b.PINS.items():
            self.assertEqual(b.digest(path),sha)
        self.assertEqual([len(c["keys"]) for c in self.commands],[1,1,1,3])
        self.assertEqual([c["condition"] for c in self.commands],[None,None,None,b.GUARD])
        self.assertEqual(sum((j["keys"] for j in self.commands),[]),list(self.slots))
        for i,c in enumerate(self.commands):
            self.assertEqual(c["policy"],key([dict(policy=key(self.slots[k]),lane="serial",
                                                revision=self.src["commit"]) for k in c["keys"]]))
            self.assertEqual(c["argv"],next(b.steps(self.root,i))["argv"])
            if i<3:
                self.assertEqual(c["argv"][1:-1],["-j1","--run",str(Path.cwd()/b.PROBE),b.ARMS[i]])
                self.assertEqual(c["env"]["LEAN_PATH"].split(":")[0],str(b.stage(self.root)))
        routes = {b.o.CHECK:dict(wave=2)}
        for wave,c in enumerate(self.commands,3):
            for i,k in enumerate(c["keys"]):
                routes[k] = dict(kind="driver",command=key(c),wave=wave,ordinal=i,output=c["output"])
        b.routes(self.commands,routes)
        for f,x in (("ordinal",1),("wave",5),("command","0"*64),("kind","additional")):
            changed = deepcopy(routes)
            changed[list(routes)[-1]][f] = x
            with self.assertRaises(ValueError):
                b.routes(self.commands,changed)
        for changes in (dict(reversed(list(self.slots.items()))),dict(list(self.slots.items())[:-1])):
            with self.assertRaises(ValueError):
                b.jobs(self.root,self.src,changes)
        changed = deepcopy(self.slots)
        changed[list(changed)[-1]]["condition"] = None
        with self.assertRaises(ValueError):
            b.jobs(self.root,self.src,changed)

    def test_serial_input_binding(self):
        # Everything including the tiny stand-in engine and auditor lives under
        # the test directory. Use the public serial reader on these mock bytes.
        trial = b.trial(self.root)
        engine,ref = trial/"engine/current",trial/"reference"
        put(engine/"example")
        tree = v.framework_accept.Tree()
        context = dict(out=str(trial),resolver=dict(lean_path=":".join(map(str,b.roots(self.root)))),
                       environment=b.environment(),tools=dict(prefix=str(b.prefix()),
                           binaries=tree.snapshot(b.prefix()/"bin"),lean=tree.snapshot(b.prefix()/"lib/lean")),
                       fixture=dict(state=dict(builds=[tree.snapshot(engine)])))
        put(trial/"context.json",cov.encode(context))
        put(trial/"serial.json",b"{}")
        audit = put(trial/"stages/Audit-profile/Audit.lean")
        files = deepcopy(self.identity["files"])
        files["Audit"].update(source_sha256=audit)
        count = modules = 0
        for group,families in dict(b.o.GROUPS,payment="payment").items():
            folder = ref/group
            rows = []
            for i,fam in enumerate(families.split()):
                selected = group=="scalar" and i==0
                names = sorted(files) if selected else sorted(files)[:5 if count<2 else 6]
                count += 1
                modules += len(names)
                commands = []
                for tag,cmd in [("inventory",["lean","--run","inspect"]),("kernel",["leanchecker","-v"])]:
                    log = f"{tag}{i}.log"
                    def observed(name):
                        if tag=="kernel":
                            return "replaying "+name
                        shape = " ".join(x["module"] for x in v.direct())
                        size = len(v.ROOTS.get(name,["control"]))
                        return f"{name}\t/fake/{name}.olean\t{size}\t{shape}"
                    sha = put(folder/log,("\n".join(map(observed,names))+"\n").encode())
                    commands.append(dict(command=cmd+names,status=0,log=log,log_sha256=sha))
                rows.append(dict(directory=f"{i:03d}-{fam}",modules=names,status="pass",stages=commands,
                                 case=dict(family=fam,k=1,n=18,shape=0),files=files,
                                 graph={r:dict(constants=len(x)) for r,x in v.ROOTS.items()}))
            if group=="payment":
                put(folder/"commands.json",cov.encode(commands))
            else:
                put(folder/"summary.json",cov.encode(dict(rows=rows,lean_path=context["resolver"]["lean_path"],
                                                          threads=1,complete=True)))
        self.assertEqual([count,modules],[23,137])
        put(trial/"summary.json",cov.encode(dict(inputs=key([context,tree.snapshot(ref),{}]),
                                                cases=count,modules=modules)))
        checked = dict(cases=count,modules=modules,receipts=[s["sha256"] for s in self.a5],
                       review=self.pin,revision=self.src["commit"])
        with patch.object(v,"AUDIT",audit),patch.object(b.o,"check",return_value=checked) as check,\
                patch.object(b.o,"jobs",return_value=[]):
            def inspect():
                return PILOT(self.root,self.src,self.pin,self.a5,2)
            proof,stable = inspect()
            check.assert_called_once_with(self.root,self.src,[],self.pin,self.a5,2)
            self.assertEqual(proof["case"],b.CASE)
            self.assertEqual(len(proof["serial"]["arguments"]),7)
            stable()
            with patch.dict(checked,revision="0"*40),self.assertRaises(ValueError):
                inspect()
            with patch.object(b,"roots",return_value=list(reversed(b.roots(self.root)))),self.assertRaises(ValueError):
                inspect()
            path = ref/"scalar/inventory0.log"
            put(path,path.read_bytes()+b"extra\n")
            with self.assertRaises(ValueError):
                inspect()
            put(engine/"extra")
            with self.assertRaises(ValueError):
                stable()

    def test_resolution(self):
        for name in ("b1_resolver.py","test_b1_resolver.py"):
            data = (V/name).read_text()
            if HERE!=V and (HERE/"resolver.py").exists():
                import resolver
                self.assertTrue(resolver.change(name).startswith("--- a/"))
                for anchor,extra in resolver.CHANGES[name]:
                    data = data.replace(anchor,anchor+extra)
            if name.startswith("b1_"):
                self.assertIn('("b1_shadow.produce", "b1_shadow.check")',data)
                self.assertIn('["a5-check", *(j["keys"][0] for j in commands)]',data)
            else:
                self.assertIn('add("shadow", 6)',data)

    def test_complete(self):
        self.complete()
        result = self.read()
        self.assertEqual([x["arm"] for x in result["active"]],list(b.ARMS))
        self.assertEqual([x["details"]["sharedExternal"] for x in result["active"]],[2]*3)
        self.assertEqual([x["otherNs"] for x in result["active"]],[171]*3)
        self.assertFalse(result["conditional"]["witness"]["triggered"])
        self.assertEqual(result["conditional"]["skipped"],list(self.slots)[3:])
        self.assertEqual(result["controls"],CONTROL)
        self.assertEqual([p["name"] for job in result["costs"] for p in job["processes"]],
                         [*b.ARMS,"controls","guard"])
        for cost in result["costs"]:
            self.assertEqual(cost["elapsedNs"],cost["additionalNs"]+sum(x["wallNs"] for x in cost["processes"]))
        self.assertEqual(result["credits"],0)
        self.assertEqual(result["conditional"]["witness"]["roots"],11)
        self.assertEqual(len({x["graph"] for x in result["active"]}),1)

    def test_mutations(self):
        self.run_one()
        iso = pair(self.root,"isolated")
        mutations = [
            lambda r:r["imports"][0].update(isMeta=True),
            lambda r:r["roots"].pop(0),
            lambda r:r["roots"][0].update(disposition="skip-duplicate"),
            lambda r:r["roots"][0].update(axioms=[]),
            lambda r:r["roots"][-1].update(forbidden=[]),
            lambda r:r["nodes"][0][3].append(v.SPEC),
            lambda r:r["nodes"][0][3].append("Theseus.Applications.private"),
            lambda r:r["parts"][0]["files"].reverse(),
            lambda r:r["parts"][0].update(entries=False),
            lambda r:r["origins"].reverse(),
            lambda r:r["origins"].pop(0),
            lambda r:r["origins"][-1].__setitem__(-1,"imported"),
            lambda r:r.update(localDuplicates=[]),
            lambda r:r.update(newBase=1),
            lambda r:r.update(cacheHits=1),
            lambda r:r["ns"].update(checking=0)]
        for i,mutate in enumerate(mutations):
            with self.subTest(mutation=i):
                changed = deepcopy(iso)
                mutate(changed[0])
                with self.assertRaises((ValueError,KeyError)):
                    b.measurement(self.root,"isolated",changed,None,200)
        with self.assertRaises(ValueError):
            b.measurement(self.root,"isolated",iso,None,28)
        for arm in b.ARMS[1:]:
            for i in range(3):
                rows = pair(self.root,arm)
                if i==0:
                    rows[1].update(newBase=not rows[1]["newBase"])
                elif i==1:
                    rows[1]["origins"].pop()
                else:
                    for row in rows:
                        row["parts"][0]["entries"] += 1
                with self.assertRaises(ValueError):
                    b.measurement(self.root,arm,rows,iso,200)
        with self.assertRaises(ValueError):
            occ.parse('{"same":true,"same":false}')
        with self.assertRaises(ValueError):
            occ.controls(dict(CONTROL,duplicate=[v.PROVIDER,"checked"]))

    def test_guard_requires_active_results(self):
        self.run_one()
        with self.assertRaises(ValueError):
            self.read()
        with self.assertRaises(FileNotFoundError):
            b.witness(self.root)
        self.run_one()
        self.run_one()
        control = self.root/"shadow-shared-graph/controls.stdout"
        put(control,cov.encode(dict(CONTROL,controls=[])))
        with self.assertRaises(ValueError):
            b.witness(self.root)
        with self.assertRaises(ValueError):
            self.run_one()

    def test_stale_pilot(self):
        self.run_one()
        put(b.stage(self.root)/"Body.olean",b"edited body")
        with self.assertRaises(ValueError):
            self.run_one()

    def test_binding_and_stamps(self):
        self.complete()
        for i in (0,1,2,3):
            with patch.dict(self.before[i],dict(sha256="0"*64)),self.assertRaises(ValueError):
                self.read()
        with patch.dict(self.a5[0],dict(sha256="2"*64)),self.assertRaises(ValueError):
            self.read()
        with patch.dict(self.commands[0],dict(condition=b.GUARD)),self.assertRaises(ValueError):
            self.read()
        put(self.root/"shadow-immutable-base/unexpected")
        with self.assertRaises(ValueError):
            self.read()

    def test_rejected_command(self):
        def too_big(spec,out,err):
            used = self.invoke(spec,out,err)
            return dict(used,peakKiB=99999999)
        with self.assertRaises(ValueError):
            self.run_one(too_big)
        self.assertTrue((self.root/"shadow-isolated/failed.json").exists())
        with self.assertRaises(ValueError):
            self.run_one()

    def test_reauthenticated_receipt(self):
        self.complete()
        path = self.root/"shadow-guard/receipt.json"
        data = b.o.read(path)
        for edit in (lambda d:d["events"][0].update(exit=1),
                     lambda d:d["events"][0].update(endNs=d["endNs"]+1),
                     lambda d:d["events"][0]["argv"].reverse(),
                     lambda d:d["observed"]["witness"].update(triggered=True),
                     lambda d:d.update(credits=4)):
            bad = deepcopy(data)
            edit(bad)
            self.before[-1]["sha256"] = put(path,cov.encode(bad))
            with self.assertRaises(ValueError):
                self.read()


if __name__=="__main__":
    unittest.main()
