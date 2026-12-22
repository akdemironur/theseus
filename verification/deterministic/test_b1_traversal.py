"""Read only public recipes and synthetic in-memory data. No authorization or runner."""
import copy
import os
from pathlib import Path
import re
import sys
import unittest


def readonly(event,args):
    if event.startswith(("subprocess.","socket.","os.exec","os.spawn","os.posix_spawn","os.fork",
                          "os.system","os.mkdir","os.remove","os.rename","os.symlink","os.link","os.chmod")):
        raise RuntimeError(event)
    if event=="open" and (args[2] or 0)&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND):
        raise RuntimeError("static inspection only")


V=Path("verification/deterministic").resolve()
if __name__=="__main__":
    sys.addaudithook(readonly)
sys.path.insert(0,str(V))
import b1_traversal as t


class Files(dict):
    def __missing__(self,rel):
        p=Path.cwd()/rel
        if p not in (Path(t.__file__),Path(t.diag.__file__)):
            assert p==p.resolve(strict=True) and p.is_relative_to(Path.cwd())
        self[rel]=dict(sha256=t.digest(p.read_bytes()))
        return self[rel]


SRC=dict(commit="0"*40,files=Files())
ROOT=Path("/tmp")


def matrix():
    mat=t.parse((V/"matrix/plan.json").read_bytes())
    mat["rows"]=[r for r in mat["rows"] if r["id"] in t.SCOPE]
    return {"slot/"+s["slot"]:s for s in t.coverage.slots(mat,["combine","joint"])}




class Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.slots=matrix()
        cls.rows=t.rows(cls.slots)
        cls.jobs=t.jobs(ROOT,SRC,cls.slots)
        cls.plans=[t.plan(SRC,s) for s in cls.rows]

    def test_manifest(self):
        self.assertEqual(len(self.jobs),36)
        ids=t.row_keys(self.slots)
        self.assertTrue(any(s["protocol"]=="paired" for s in self.slots.values()))
        self.assertEqual(len(set(j["output"] for j in self.jobs)),36)
        self.assertEqual([j["keys"] for j in self.jobs],[[k] for k in ids])
        for j in self.jobs:
            self.assertEqual(j["lane"],"serial")
            self.assertEqual(self.slots[j["keys"][0]]["protocol"],"compare")
        for change in ("slot","order","arm","controls","replay","lane","protocol"):
            slots=copy.deepcopy(self.slots)
            slots[ids[7]][change]=None
            with self.assertRaises((KeyError,ValueError)):
                t.row_keys(slots)
        with self.assertRaises(ValueError):
            t.row_keys(dict(reversed(self.slots.items())))
        source=copy.deepcopy(SRC)
        source["files"][str(t.SOURCE[t.SEP])]["sha256"]="0"*64
        with self.assertRaises(ValueError):
            t.jobs(ROOT,source,self.slots)

    def test_projection_bytes(self):
        cuts=[{n:t.digest(b) for n,b in t.close(SRC,s)[0].items()} for s in self.rows]
        self.assertEqual(t.key(cuts),"097bbcaae69261b91f9ac045a6d42b53cc4e7b5a5e438e422da91f159e2306e0")

    def test_chronology(self):
        reviewed={j["keys"][0]:dict(kind="driver",wave=n+1,output=j["output"],ordinal=0,command=t.key(j))
                  for n,j in enumerate(self.jobs)}
        t.routes(self.slots,self.jobs,reviewed)
        for label,wrong in (("command","0"*64),("ordinal",1),("kind","controller"),("wave",3)):
            edit=copy.deepcopy(reviewed)
            edit[self.jobs[3]["keys"][0]][label]=wrong
            with self.assertRaises(ValueError):
                t.routes(self.slots,self.jobs,edit)

    def test_module_plans(self):
        for p,j in zip(self.plans,self.jobs,strict=True):
            root=ROOT/j["output"]
            steps=list(t.steps(root,j,p))
            self.assertEqual(len({x["name"] for x in steps}),len(steps))
            self.assertEqual(steps[-1]["name"],"kernel")
            self.assertEqual(steps[-1]["argv"][5:],j["argv"])
            self.assertEqual(j["argv"],[str(t.KERNEL),"-v",p.mod])
            self.assertEqual([x["name"][8:] for x in steps if x["name"].startswith("compile-")],p.order)
            self.assertEqual(len(set(p.order)),len(p.order))
            self.assertNotIn(t.TAIL,p.primary)
            self.assertEqual(p.order[-1],t.TAIL)
            self.assertEqual(p.primary[-1],p.mod)
            self.assertTrue(set(t.controls(p.case).values())<=set(p.claims))
            for x in steps:
                self.assertEqual(x["argv"][4],str(root/"logs"/(x["name"]+".rss")))
                self.assertEqual(x["env"],j["env"])
                self.assertEqual(x["env"]["LEAN_NUM_THREADS"],"1")
                if x["name"].startswith("compile-"):
                    self.assertEqual(x["argv"][6:9],["-j1","-DElab.async=false","-R"])
                if x["name"]=="terms":
                    self.assertEqual(x["argv"][9:],[str(root/"work"/t.file(m,".olean"))
                                                  for m in t.term_modules(p)])
                if x["name"]=="support":
                    self.assertEqual(x["argv"][7:],[m for m in p.order if m!=p.mod])
            native=[x for x in steps if x["name"].startswith(("write-","read-"))]
            if p.case=="owner-gate":
                self.assertEqual([x["name"] for x in native],["write-Program","read-Program"])
                self.assertEqual(native[0]["argv"][7:],["case.cpp",str(root/"work/Program.lean"),
                    "--name","Campaign.program","--link","examples/library/unique_int.hpp","--declarations","--write"])
                self.assertEqual(native[0]["cwd"],str(root/"work/fixture"))
            elif p.case=="iterator":
                self.assertFalse(native)
            else:
                self.assertEqual([x["name"] for x in native],["read-"+t.LIB])
                self.assertEqual(native[0]["argv"][7:],[t.HEADER,str(root/"work"/t.file(t.LIB)),
                    "--name",t.N+"JointPartial.program","--library","--declarations"])
                # The checked-in public header relationship is checked without the CLI.
                msg=f'Checked {t.HEADER} as {t.N}JointPartial.program in {Path.cwd()/t.file(t.LIB)}\n'
                t.base.native(SRC,p,t.LIB,Path.cwd(),msg.encode())

    def test_separate_scope(self):
        for p in self.plans[:18]:
            s=p.s
            case,i=p.case,s["order"]
            primary="\n".join(p.inputs[t.file(m)].decode() for m in p.primary)
            self.assertNotIn("namespace Theseus.Tests.JointPartial.Witness",primary)
            self.assertEqual("theorem byHandOwn" in primary,i in (0,1,5))
            self.assertEqual("theorem byHandCost" in primary,i in (0,1,4))
            self.assertEqual("theorem realize" in p.inputs[t.file(t.SEP)].decode(),i!=3)
            self.assertEqual("theorem manualStop" in primary,i in (0,1,5))
            for k,other in enumerate(t.DIRECT):
                basis=["tests.framework.JointLoop","tests.framework.JointDrain",t.P+"Check"][k]
                source=p.inputs[t.file(basis)].decode() if basis in p.primary else ""
                self.assertEqual(bool(re.search("^theorem "+other.split(".")[-1]+r"\b",source,re.M)),
                                 i==3 and k==list(t.PARTS).index(case))
            root=p.inputs[t.file(p.mod)].decode()
            self.assertIn("theorem "+p.claim.split(".")[-1]+" ",root)
            candidates=[self.plans[x].claim.split(".")[-1] for x in range(2,6)]
            self.assertEqual([x for x in candidates if "theorem "+x+" " in root],
                             [] if i<2 else [p.claim.split(".")[-1]])
            blocked,need=t.dependencies(s)
            self.assertFalse(set(need)&set(blocked))
            if i==3:
                self.assertIn(t.S[:-1],blocked)
            else:
                self.assertIn(t.S+"inferCosts",need if i in (2,5) else blocked)
            detail=p.inputs[t.file("TraversalCases")]
            if i>=4 and p.case=="partial":
                self.assertEqual(detail.count(b"fail_if_success"),2)
            if p.case=="drain":
                self.assertIn(b"h.freed j old",detail)
            self.assertEqual(t.LIB in p.primary,case=="partial")
            self.assertTrue(t.LIB in p.order)

    def test_combinations(self):
        for p in self.plans[18:]:
            prefix,suffixes=t.MIX[p.case]
            self.assertEqual([prefix+x for x in suffixes if prefix+x in p.order],[p.mod])
            self.assertEqual(p.inputs[t.file(p.mod)],t.get(SRC,t.SOURCE[p.mod]))
            after=p.inputs[t.file(prefix+"Audit")].decode()
            self.assertIn("checkPass env",after)
            self.assertEqual(after.count("import "+p.mod+"\n"),int(prefix==t.OWNER))
            self.assertIn("theorem "+p.claim.split(".")[-1]+" ",p.inputs[t.file(p.mod)].decode())
            if prefix==t.ITER:
                link=p.inputs[t.file(prefix+"Links")].decode()
                self.assertEqual(link.count("theorem link"),1)
                self.assertIn("import "+p.mod+"\n",link)
                self.assertIn("private theorem expected",after)
                self.assertIn("v.type.equal same",after)
                self.assertTrue("MixIteratorLinks" not in p.primary)
                self.assertNotIn("JoinIteratorLink",p.primary)
                self.assertNotIn(b"theorem joined ",p.inputs["JoinIterator.lean"])
                self.assertNotIn(b"theorem withSaved ",p.inputs["JoinSaved.lean"])
                self.assertIn(b"theorem withSaved ",p.inputs["JoinIteratorLink.lean"])
            else:
                self.assertIn("decl.type.equal",after)
                self.assertIn("JoinOwnerCompare",p.order)
                self.assertNotIn("MixOwnerControls",p.primary)
                self.assertNotIn("JoinOwnerReference",p.primary)
                self.assertNotIn("JoinOwner",p.primary)
                self.assertNotIn(b"theorem named ",p.inputs["JoinOwnerCompare.lean"])
                self.assertIn(b"theorem normalized ",p.inputs["JoinOwnerReference.lean"])

    def test_terms(self):
        shape=dict(expanded=dict(nodes=11,binders=2,depth=5),distinct=7)
        p=self.plans[22]
        data=[]
        for n in t.term_modules(p):
            name=p.claim if n==p.mod else "support"
            data.append(dict(path=str(ROOT/t.file(n,".olean")),imports=["Init","Init",*p.parents[n]],
                             declarations=[dict(name=name,theorem=True,type=shape,body=shape)]))
        def read(xs):
            return t.term_report(p,ROOT,b"\n".join(map(t.encode,xs)))
        view=read(data)
        self.assertEqual(view["endpoint"]["name"],p.claim)
        self.assertEqual(view["localBodies"],dict(occurrences=11*len(data),distinctSum=7*len(data)))
        self.assertEqual(view["otherBodies"],dict(occurrences=11*(len(data)-1),distinctSum=7*(len(data)-1)))
        # Adding an auxiliary changes both totals and leaves the endpoint fixed.
        with_helper=copy.deepcopy(data)
        with_helper[-1]["declarations"].append(dict(name="extra",theorem=True,type=shape,body=shape))
        extra=read(with_helper)
        self.assertEqual(view["endpoint"],extra["endpoint"])
        self.assertEqual(view["localBodies"],extra["otherBodies"])
        for x in (data[:-1],list(reversed(data)),data+[data[0]]):
            with self.assertRaises(ValueError):
                read(x)
        for field,wrong in [("name","unrelated"),("theorem",False),("body",None),("type",dict(shape,distinct=15))]:
            edit=copy.deepcopy(data)
            edit[-1]["declarations"][0][field]=wrong
            with self.assertRaises(ValueError):
                read(edit)

    def test_audit(self):
        for p in self.plans:
            lines=["'"+q+"' depends on axioms: [Quot.sound, propext]" for q in p.claims]+[t.marker(p)]
            def read(xs):
                return t.audit(p,"\n".join(xs).encode())
            self.assertEqual(list(read(lines)),p.claims)
            for bad in (lines[:-1],lines[1:],lines+lines[:1],
                        [lines[0].replace("Quot.sound","sorryAx"),*lines[1:]]):
                with self.assertRaises(ValueError):
                    read(bad)

    def test_profiles(self):
        for p in self.plans[18:]:
            i=p.s["order"]
            size=1920+len(p.primary)
            measures={"closure-"+p.mod:dict(size=size,sdk=["Theseus"]),
                      "compile-"+p.mod:dict(elapsedNs=1000)}
            frames=[]
            if p.case=="owner-gate":
                imports=dict(arm=p.claim,closure=size-1,project=1,support=p.primary[:-1])
                head="owner-imports "+t.encode(imports).decode()
                labels=[("entry",1),("search",3),("split",0),("split",0),("split",0)]
                if i in (1,8):
                    labels.append(("recipe",0))
                if i in (3,6,7,8):
                    labels.append(("sharing",0))
                for n,(label,goals) in enumerate(labels):
                    frames.append(f"owner-cost {label} ns={2**n} beats=1 goals={goals}")
            else:
                head=f"iterator-imports {p.mod} {size-1}"
            if i in (3,6,7,8):
                counts=dict(visited=19,depth=4,binders=2,scopes=1,eligible=6,distinct=3,hits=3,reused=3,mismatches=0)
                frames.append(f"normalize (some {p.claim}) sharing=true "+t.encode(counts).decode())
            def read(xs,label=head):
                return t.details(p,"\n".join(xs),label,measures)
            self.assertEqual(read(frames)["resourceScript"],(dict(indices=[0],sites=3)
                if p.case=="owner-gate" else dict(indices=[2,0],sites=1)) if i in (2,6,8) else None)
            self.assertEqual(read(frames)["recipeNodes"],(5 if p.case=="owner-gate" else 3) if i in (1,8) else None)
            with self.assertRaises(ValueError):
                read(frames, "")
            if frames:
                with self.assertRaises(ValueError):
                    read(frames[:-1])
            if p.case=="owner-gate":
                with self.assertRaises(ValueError):
                    read([f.replace("goals=3","goals=0") for f in frames])
            if i in (3,6,7,8):
                with self.assertRaises(ValueError):
                    read([f.replace("sharing=true","sharing=false") for f in frames])


    def test_nonamortized(self):
        charges=[]
        costs={"elapsedNs":3}
        for p in self.plans:
            step=dict(elapsedNs=4,report=dict(endpoint=dict(name=p.claim,type={"nodes":5})))
            amounts={"same":dict(path="file",sha256="a"*64,tokens=2)}
            charges.append(dict(case=p.case,arm=p.s["arm"],claim=p.claim,steps={"terms":step},
                sources=amounts,cost=dict(chargedNs=8,outsideStagesNs=4,tokens=2)))
        view=t.summary(costs,charges)
        self.assertEqual((view["attemptTokens"],view["distinctTokens"]),(72,2))
        self.assertEqual((view["ownerNs"],view["chargedNs"]),(288,291))
        self.assertFalse(view["acceptance"])
        for field in ("chargedNs","outsideStagesNs","tokens"):
            bad=copy.deepcopy(charges)
            bad[-1]["cost"][field]+=1
            with self.assertRaises(ValueError):
                t.summary(costs,bad)
        charges[-1]["steps"]["terms"]["report"]["endpoint"]["type"]["nodes"]=9
        with self.assertRaises(ValueError):
            t.summary(costs,charges)


    def test_raw_round_trip(self):
        # One hypothetical record stream. Even if a raw step is rebound to
        # changed bytes the independent semantic checks must still fire.
        from io import BytesIO
        from unittest.mock import patch
        n=20
        job=self.jobs[n]
        p=self.plans[n]
        folder=ROOT/job["output"]
        work=folder/"work"
        blobs={work/f:data for f,data in p.inputs.items()}
        def write(name,payload):
            blobs[folder/"logs"/(name+".stdout")]=payload
        def fake(path):
            return t.NS(read_bytes=lambda:blobs[path],open=lambda mode:BytesIO(blobs[path]),
                        stat=lambda:t.NS(st_size=len(blobs[path])))
        def closure(items):
            return ("\n".join([f"Init\t{t.base.CHAIN[-1]}/Init.olean",
                    *(name+"\t"+str(work/t.file(name,".olean")) for name in items)])+"\n").encode()
        nodes=dict(expanded=dict(nodes=5,depth=3,binders=2),distinct=4)
        steps=list(t.steps(folder,job,p))
        for st in steps:
            m=st["name"]
            if st["artifact"]:
                blobs[work/st["artifact"]]=b"olean\x04\x014.37.1\0"+m.encode()
            for ext,data in [("stderr",b""),("stdout",b""),("rss",b"30\n")]:
                blobs[folder/"logs"/(m+"."+ext)]=data
        write("closure-"+p.mod,closure(p.primary))
        write("closure-"+t.TAIL,closure(p.order))
        write("compile-"+t.TAIL,("\n".join("'"+a+"' does not depend on any axioms" for a in p.claims)
                                +"\n"+t.marker(p)+"\n").encode())
        write("compile-MixIteratorAudit",f"iterator-imports {p.mod} {len(p.primary)}\n".encode())
        write("terms",b"".join(t.encode(dict(path=str(work/t.file(m,".olean")),
            imports=["Init",*p.parents[m]],declarations=[dict(name=p.claim if m==p.mod else m,
            type=nodes,body=nodes,theorem=True)]))+b"\n" for m in t.term_modules(p)))
        write("support","".join("replaying "+x+"\n" for x in p.order if x!=p.mod).encode())
        write("kernel",f"replaying {p.mod}\n".encode())
        for obj,attr,value in [(t,"direct",fake),(t.base,"direct",fake),(Path,"is_file",lambda x:True),
                    (Path,"resolve",lambda x,strict=False:x),(os.path,"lexists",blobs.__contains__)]:
            self.enterContext(patch.object(obj,attr,value))

        def records():
            return [t.base.capture(folder,st,2*i+1,2*i+2,0) for i,st in enumerate(steps)]
        def report(rs):
            return t.review(SRC,{},folder,job,p,rs,1,2*len(steps)+1)
        rows=records()
        data,files=report(rows)
        self.assertEqual(files,{str(q.relative_to(folder)) for q in blobs})
        self.assertEqual(data["cost"]["outsideStagesNs"],len(steps))
        for bad in (rows[:-1],rows[:1]+rows,rows[:-1]+[dict(rows[-1],exit=2)],
                    rows[:-1]+[dict(rows[-1],startNs=1)]):
            with self.assertRaises(ValueError):
                report(bad)
        for stage,bad in [("closure-"+p.mod,closure(p.order)),("kernel",b"replaying Other\n"),
                          ("compile-"+t.TAIL,b""),("terms",b""),("support",b"")]:
            f=folder/"logs"/(stage+".stdout")
            old=blobs[f]
            write(stage,bad)
            for rs in [rows,records()]:
                with self.assertRaises(ValueError):
                    report(rs)
            write(stage,old)
        blobs[work/t.file(p.mod)]+=b" "
        with self.assertRaises(ValueError):
            report(records())


if __name__=="__main__":
    unittest.main()
