"""Public sources + in-memory schema mutations. No proof or launcher calls."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import os
import sys
import unittest

def readonly(event,args):
    if event.startswith(("subprocess.","socket.","os.exec","os.spawn","os.posix_spawn","os.fork",
                          "os.system","os.mkdir","os.remove","os.rename","os.symlink","os.link","os.chmod")):
        raise RuntimeError(event)
    if event=="open" and (args[2] or 0)&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND):
        raise RuntimeError("static inspection only")


if __name__=="__main__":
    sys.addaudithook(readonly)
sys.path.insert(0,str(Path("verification/deterministic").resolve()))
import b1_diagnose as d


class Files(dict):
    def __missing__(self,rel):
        p=Path.cwd()/rel
        if p not in [Path(d.__file__),Path(d.base.__file__)]:
            assert p==p.resolve(strict=True) and p.is_relative_to(Path.cwd())
        self[rel]=dict(sha256=d.digest(p.read_bytes()))
        return self[rel]


SRC=dict(commit="0"*40,files=Files())
ROOT=Path("/tmp")


def events(plan):
    # A synthetic schema skeleton exercises the data decoder only.
    scripts,acts=d.actions(plan)
    traces=[]
    for (root,script),actions in zip(scripts,acts,strict=True):
        initial=[(0,),(1,)] if root==d.SUITE+"sibling" else [()]
        pending=initial[:]
        seen={}
        def node(path):
            if path not in seen:
                context=[dict(index=i,name=n,binder="t",kind="t",type="T",value=None) for i,n in
                         enumerate(["bound","atFirst","atSecond","atInner","atOuter"])]
                seen[path]=dict(occurrence=d.render(root,path),path=list(path),
                    parent=None if path in initial else d.render(root,path[:-1]),
                    declaration=None,details=dict(role="premise"),label="",phase="proof",rule="",
                    resources="",locals=context,target="T",expanded="T",first="",last="")
            return seen[path]
        first=None
        trials=[]
        for i,((path,count),(_,probe)) in enumerate(zip(script,actions,strict=True)):
            p=tuple(map(int,path))
            failure=proof=None
            if isinstance(count,(str,tuple)):
                failure=count[0] if isinstance(count,tuple) else count
                if "range contract" in failure:
                    failure="tests/framework/erase.cpp:10:5: "+failure
                if first is None:
                    first=i
            else:
                children=[p+(j,) for j in range(count or 0)]
                proof=dict(head=None,constants=[],requiredChildren=[d.render(root,c) for c in children])
                if not probe:
                    k=pending.index(p)
                    pending[k:k+1]=children
            trials.append(dict(before=node(p),failure=failure,proof=proof,alternative=probe,
                               committed=not probe and failure is None))
        remaining=[node(path) for path in pending]
        if root==d.SUITE+"award":
            trials[1]["proof"]["head"]="Theseus.Framework.Definition.refSpec"
            remaining[0].update(details=dict(role="reference body"),
                declaration=dict(key='"_Z5awardRi"',evidence="Definition.link",program="p"),
                first="examples/library/award.hpp:4:3",last="examples/library/award.hpp:4:19")
        if root==d.SUITE+"sibling":
            for g in remaining:
                g["label"]="equal"
        if root==d.SUITE+"branch":
            remaining[0]["label"]="branch.positive"
        if root in (d.SUITE+"short",d.SUITE+"taken"):
            trials[1]["before"]["details"]=dict(role="short circuit",charge="nat_lit 0" if root.endswith("short") else "d")
            trials[1]["proof"]["head"]="Theseus.Framework.Automatic.Right."+(
                "short" if root.endswith("short") else "more")
        if root==d.ERASE+"clearAll":
            trials[15]["before"].update(first="tests/framework/erase.cpp:4:9",last="tests/framework/erase.cpp:4:23",
                declaration=dict(key='"_Z9clear_allPii"',evidence="selected",program="p"))
            for i in (6,8):
                trials[i]["before"].update(label="loop.check",phase=str(i),target=str(i))
        if root.startswith("InspectGuard."):
            for i,x in enumerate(["5:29","6:29"] if "Move" in root else ["8:20","9:22","9:47"]):
                node((i,0)).update(label="guard.right",first="case.cpp:"+x,details=dict(role="short circuit",charge="c",before="p",after="q",program="m"))
        for trial in trials:
            if (proof:=trial["proof"]) and proof["head"] is not None:
                proof["constants"]=[proof["head"]]
        traces.append(dict(schema=2,firstFailure=first,trials=trials,remaining=remaining))
    return d.parse(d.encode(traces))


class Inspect(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _,matrix,panel=d.coverage.policies()
        cls.slots,cls.groups=d.coverage.inventory(matrix,panel,[])
        cls.jobs=d.jobs(ROOT,SRC,cls.slots)
        cls.plans={case:d.plan(SRC,case) for case in d.CASES}
        cls.traces={c:events(p) for c,p in cls.plans.items()}

    def test_actions(self):
        for case,count in zip(d.CASES,(17,24,16,18),strict=True):
            with self.subTest(case=case):
                detail=d.claims(self.plans[case],self.traces[case])
                self.assertEqual(sum(t["events"] for t in detail["tracks"]),count)
                self.assertEqual(detail["report"]["before"],detail["replay"]["before"])
                self.assertLess(detail["report"]["trial"],detail["replay"]["trial"])

    def test_cuts(self):
        for case,role in d.GUARDS.items():
            other="Move" if role=="Pop" else "Pop"
            data=self.plans[case].inputs
            link=data["GuardLink.lean"].decode()
            audit=data["InspectGuardAudit.lean"].decode()
            self.assertIn("import Guard"+role+"\n",link)
            self.assertNotIn("Guard"+other,link)
            self.assertNotIn("import InspectGuard"+other,audit)
            self.assertNotIn("``"+other+".",audit)
            self.assertIn("verify env `InspectGuard."+role,audit)
            self.assertNotIn("verify env `InspectGuard."+other,audit)
            self.assertIn("(``"+role+".client,",audit)
            self.assertEqual(audit.count("#print axioms "),2)
            self.assertIn("changed judgment",audit)
            self.assertIn("openImports env `InspectGuard"+role,audit)
            self.assertIn("checkPass env [current]",audit)
            self.assertIn("cpp_replay",data["InspectGuard"+role+".lean"].decode())

    def test_ownership(self):
        self.assertEqual(len(self.jobs),4)
        self.assertEqual(set().union(*(d.controls(c) for c in d.CASES)),set(d.CONTROLS))
        self.assertNotIn("search:exhausted",d.controls("owner-gate"))
        self.assertNotIn("selection:ambiguous-site",d.controls("award"))
        routes={}
        for i,j in enumerate(self.jobs):
            for n,k in enumerate(j["keys"]):
                self.assertEqual(j["keys"],self.groups[k])
                self.assertEqual(self.slots[k]["arm"],d.ARMS[n])
                routes[k]=dict(kind="driver",ordinal=n,wave=i+1,command=d.key(j),output=j["output"])
        d.routes(self.jobs,routes)
        for prop,value in [("wave",2),("kind","additional"),("ordinal",0),("command","other")]:
            bad=deepcopy(routes)
            bad[self.jobs[0]["keys"][1]][prop]=value
            with self.assertRaises(ValueError):
                d.routes(self.jobs,bad)
        bad=deepcopy(self.slots)
        bad[self.jobs[-1]["keys"][-1]]["controls"].pop()
        with self.assertRaises(ValueError):
            d.rows(bad)

    def test_grouping(self):
        # Mutate in-memory reservation order, without creating a plan or a scheduler.
        slots=dict(self.slots)
        first,second,_=self.jobs[0]["keys"]
        slots[first],slots[second]=slots[second],slots[first]
        with self.assertRaisesRegex(ValueError,"inspector order"):
            d.coverage.order.groups(slots)
        slots.pop(first)
        with self.assertRaisesRegex(ValueError,"inspector order"):
            d.coverage.order.groups(slots)

    def test_commands(self):
        gross=0
        unique={}
        totals=Counter()
        byfile=Counter()
        for (case,p),job in zip(self.plans.items(),self.jobs,strict=True):
            commands=list(d.steps(ROOT/job["output"],job,p))
            self.assertEqual(commands[-1]["argv"][5:],[str(d.KERNEL),"-v",*p.targets])
            self.assertEqual([c["artifact"] for c in commands if c["name"].startswith("compile-")],
                             [d.file(m,".olean") for m in p.order])
            self.assertTrue(all("-DElab.async=false" in c["argv"] for c in commands
                                if c["name"].startswith("compile-")))
            if case in d.NATIVE:
                write,read=commands[:2]
                self.assertEqual(write["argv"][5:-1],read["argv"][5:])
                self.assertEqual(write["argv"][-1],"--write")
                if case in d.GUARDS:
                    self.assertEqual(write["argv"][7],"case.cpp")
                    self.assertTrue(write["cwd"].endswith("/work/fixture"))
                    self.assertEqual(p.inputs["fixture/case.cpp"],d.get(SRC,d.NATIVE[case][2]))
            known=sum(x["tokens"] for x in p.prices.values())
            gross+=known
            totals.update(modules=len(p.order),commands=len(commands),translations=len(p.trans))
            for r in p.prices.values():
                unique[r["path"],r["sha256"]]=r["tokens"]
                byfile[r["path"]]+=r["tokens"]
            print(case,len(p.order),len(commands),known)
        print(dict(totals),gross,sum(unique.values()),byfile.most_common())

    def test_reports(self):
        for case,p in self.plans.items():
            logs={}
            for m in p.targets:
                prefix={d.AWARD:"","InspectErase":d.ERASE,"InspectEraseCaller":d.ERASE,
                        "InspectEraseAudit":d.ERASE,"InspectGuardAudit":"InspectGuard.",
                        "InspectGuardMove":"InspectGuard.Move.","InspectGuardPop":"InspectGuard.Pop."}[m]
                traces=self.traces[case]
                if m.endswith("Audit"):
                    traces=[]
                elif case=="erase":
                    traces=traces[:1] if m=="InspectErase" else traces[1:]
                log=[d.encode(t).decode() for t in traces]
                for x in p.inputs[d.file(m)].decode().splitlines():
                    if x.startswith("#print axioms "):
                        log.append(f"'{prefix}{x.split()[-1]}' depends on axioms: [propext]")
                if m=="InspectEraseAudit":
                    log.extend(["Erase.clearAll, inspected clearAll and caller contract match",
                        "checked producer, open consumer, framed application and installed proof dependencies"])
                if m=="InspectGuardAudit":
                    role=d.GUARDS[case]
                    ns="InspectGuard."+role
                    op,n,skip=("GuardPop.consume",1,2) if role=="Pop" else ("GuardMove.observeGet",3,1)
                    for name,k in [("Theseus.Framework.Automatic.Right.short",skip),
                        ("Theseus.Framework.Automatic.Right.more",1),("InspectGuard.selected",skip+1),
                        ("InspectGuard.resolve",skip+1),(op,n),("Theseus.Framework.Take.restore",skip)]:
                        log.append(f"{ns}.client uses {name} {k} times")
                    for t in ("client","complete","verified"):
                        log.append(f"matched {ns}.{t} with Guard{role}.{t}")
                logs[m]=("\n".join(log)+"\n").encode()
            d.transcript(p,logs)
            last=p.targets[-1]
            for bad in (logs[last].replace(b"propext",b"sorryAx",1),
                        b"\n".join(logs[last].splitlines()[:-1])):
                with self.assertRaises(ValueError):
                    d.transcript(p,{**logs,last:bad})
            if case=="erase":
                moved=logs.copy()
                raw=moved["InspectEraseCaller"].splitlines(True)
                moved["InspectErase"]+=raw[0]
                moved["InspectEraseCaller"]=b"".join(raw[1:])
                with self.assertRaisesRegex(ValueError,"event origin"):
                    d.transcript(p,moved)

    def test_mutations(self):
        mutations=[
            ("award",lambda e:e[0]["remaining"][0].update(first="shifted")),
            ("award",lambda e:e[0]["trials"][0].update(failure="fuel")),
            ("award",lambda e:e[0]["trials"][1]["proof"].update(constants=[])),
            ("erase",lambda e:e[0]["trials"][16]["proof"].update(head="unknown")),
            ("list-gate",lambda e:e[0]["trials"][15]["proof"].update(constants=["x","x"])),
            ("award",lambda e:e[2]["trials"][0]["proof"]["requiredChildren"].pop()),
            ("award",lambda e:e[3]["trials"][0].update(committed=True)),
            ("award",lambda e:e[4]["remaining"][0].update(occurrence="wrong")),
            ("award",lambda e:e[7].update(firstFailure=False)),
            ("erase",lambda e:e[0]["trials"][15]["before"]["locals"][0].update(type="X")),
            ("erase",lambda e:e[0]["trials"][16]["before"].update(path=[0,0,5,1])),
            ("erase",lambda e:e[0]["trials"][17]["proof"].update(requiredChildren=[])),
            ("erase",lambda e:e[0]["trials"][9]["before"].update(parent=None)),
            ("erase",lambda e:e[1]["trials"][1].update(failure="missing range contract")),
            ("erase",lambda e:e[2]["trials"][0].update(failure="unsupported")),
            ("owner-gate",lambda e:e[0]["trials"][4].update(failure="unknown failure")),
            ("owner-gate",lambda e:e[0]["trials"][7].update(failure=d.NEED)),
            ("owner-gate",lambda e:e[0]["trials"][11].update(failure=d.RULE)),
            ("list-gate",lambda e:e[0]["trials"][13].update(failure=d.NEED)),
            ("list-gate",lambda e:e[0]["trials"][15]["proof"].update(constants=["sorryAx"])),
            ("list-gate",lambda e:e[0]["trials"][16].update(committed=True)),
            ("list-gate",lambda e:e[0]["remaining"].reverse()),
            ("list-gate",lambda e:e[0]["trials"].pop()),
        ]
        for i,(case,f) in enumerate(mutations):
            with self.subTest(case=case,i=i):
                traces=deepcopy(self.traces[case])
                f(traces)
                with self.assertRaises(ValueError):
                    d.claims(self.plans[case],traces)


if __name__=="__main__":
    unittest.main()
