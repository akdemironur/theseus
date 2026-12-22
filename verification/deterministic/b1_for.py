"""B1 lowering comparisons. One independent pinned C++ projection per serial owner."""
import ast
import copy
import json
from pathlib import Path
import re
import sys
import time

import b1_lowercuts as q
import b1_traces as t
import b1_projection as p
from b1_projection import ROOT,need,same,key,intval,digest,replay,catalog,cov

SELF = p.BASE+"b1_for.py"
DRIVER = q.SITE+"project.py"
HEADER = q.SITE+"loops.hpp"
KEY = q.SITE+"key.hpp"
CLI = ".lake/build/bin/theseus"
CLANG = "/usr/bin/clang++-22"
VERSION = "Ubuntu clang version 22.1.2 (1ubuntu1)"
SOURCES = {
    DRIVER:"040f9ee97b5e0ddec37eec0155642391b9cfb1909fd91c01cc2783179602aa59",
    HEADER:"f9e72fea83fe3f0ba8117ed6a94ce74bdc51a0ff53d885510a6ffa6b99f3593e",
    KEY:"6ecdbffb132c155c8d5b1bd13a5cc527c8e8862dc393ff742e61b92123255f87",
}
NORMAL = {
    "LowerTyped.lean":"f19ea38e9f30fa7e7499e1ef8d64f240ca938cfc5452c4a44f5686ca9b739b73",
    "LowerSource.lean":"61a33478acde080c0c0fe7d3c9384fd43119fc9fa55b812c59d7e1dfd075786e",
    "nodes.json":"8047adfa8f492c64a963f924a2f67e21dfc16a17baeef3c74a378dfbf63acba4",
}
GENERATED = {"LowerTyped":q.FW,"LowerSource":"Theseus.Declarations"}
POLICY = {
    "binding":"496b7d13deeecd51287f5075c916599524114093c10813e9e396f421aea03d17",
    "lowering":"031b16b28651af7259f80e7e461a253546cb8de86ede07e4b01178b519c8fbe6",
}
MODES = {"binding":["occurrence-ledger","binding-projection","lookup-laws"],
         "lowering":["typed-projection","semantics","cast-laws","stuttering-measure","certificate"]}
ENTRY = q.PATH+"EntryProof"


def proof_graph(folder,texts):
    """Compile the same local support as project.py. Only include genuinely used imports."""
    table = {}
    generated = folder.parent/"projection"
    tests = {"tests.framework.AuditModules","tests.framework.KernelDeps",ENTRY,q.PATH+"EntryStart"}
    engines = set(catalog.ENGINES) | set(p.n.phases.ENGINES.split())
    def visit(name):
        if name in table or name in texts or name.partition(".")[0] in catalog.EXTERNAL:
            return
        if name in GENERATED:
            base,src = str(generated),str(generated/(name+".lean"))
            deps = [GENERATED[name]]
            build = True
        else:
            need(name.startswith("Theseus.") or name in tests,"unapproved helper "+name)
            base,src = ".",name.replace(".","/")+".lean"
            deps = catalog.imports(name,src)
            build = (name in tests or name.startswith(q.FW) or
                     (name.startswith("Theseus.Framework.") and name.split(".")[-1] in engines))
        for dep in deps:
            visit(dep)
            build |= table.get(dep,{}).get("compile",False)
        table[name] = dict(base=base,path=src,imports=deps,compile=build)
    for text in texts.values():
        for name in re.findall(r"^import (\S+)$",text,re.M):
            visit(name)
    return p.graph(folder,texts,(table,{}),q.FINAL)


def proof_roles(s):
    f = s["case"][4:]
    names = lambda *items:[q.NS+"."+n for n in items]
    if s["row"]=="binding":
        return {"embedding":names("verdict"),"lowering":names("realized"),"realization":names("verified")}
    return {"lowering":names(f+"Simulation"),"simulation":names(f+"FromCall")+[q.FW+".Entry.progress"],
            "safety":names("verified")+[q.FW+".Entry.safe",q.FW+".Entry.partialPost"],
            "link":names(f+"Dispatch",f+"Passage"),"witness":names(f+"Run")}


def refusals(s):
    find = s["case"]=="for-find"
    def names(*items):
        return [q.NS+"."+n for n in items]
    if s["row"]=="binding":
        base = {"selection:swapped-owner":names("swapped","displaced"),
                "selection:missing-cast":["projection/missing-cast",*names("castRejected")]}
        if find:
            base["selection:stale-included-field"] = names("staleField","staleLayout")
        return base
    return {"selection:unsupported-node":["projection/unsupported-node"],
            "proof:naive-append":names("appendSkipped","naiveSteps","naiveRetest","actualRetest"),
            "proof:omitted-order":names("omittedOrder"),"proof:flattened-scope":names("flatRejected"),
            "proof:missing-increment":names("incrementRejected"),
            "proof:increment-after-return":names("noIncrementAfterReturn"),
            "proof:hidden-fault":names("lateFault","nullReference") if find else names("noRoom"),
            "audit:importer-as-reference":[q.FINAL+":blocked-native"]}


class Proof(t.Review):
    SELF, SITES, MEASURED, AUDIT = SELF, q.SITES, q.OP, q.FINAL
    endpoints,controls = staticmethod(proof_roles),staticmethod(refusals)

    def __init__(self,row):
        self.ROW,self.ARMS,self.POLICY,self.CHARGES = row,q.ARMS[row],POLICY[row],MODES[row]
        sources = {"Select","Check","Controls","TickBinding"} if row=="binding" else {
            "Select","Check","Controls","Direct","EntryChecked","EntryDirect","EntryCases","ExitSites","Witness"}
        self.PINS = {f:h for f,h in q.PINS.items() if Path(f).stem in sources}
        self.front = p.BASE+"b1_"+row+".py"

    def location(self,root,src):
        super().location(root,src)
        for path,module in ((q.SELF,q),(self.front,sys.modules["b1_"+self.ROW])):
            same(Path(module.__file__).resolve()==ROOT/path,True,"installed reader")
            same(digest(ROOT/path),src["files"][path]["sha256"],"reader identity")

    def support(self):
        for path,h in {**self.PINS,**SOURCES}.items():
            same(digest(ROOT/path),h,"projection template "+path)

    def inputs(self,case,s,texts):
        return super().inputs(case,s,texts) | {q.SELF,self.front,*SOURCES}

    def design(self,folder,s,deps):
        texts = q.texts(s["row"],s["case"],s["arm"])
        case = proof_graph(folder,texts)
        visible = p.links.restrict(q.OP,case["graph"],{})["order"]
        same(visible,case["order"][:len(visible)],"controls preceded proof")
        same([m for m in visible if m in texts],[q.OP],"unexpected local input")
        need(set(GENERATED)<=set(visible),"incomplete native or source binding")
        same(q.FW+"Check" in visible,s["arm"]!="direct-simulation","certificate visibility")
        same(ENTRY in visible,self.ROW=="lowering","invocation support")
        return texts,case

    def recipe(self,folder,slot,deps):
        texts,case,files = super().recipe(folder,slot,deps)
        for m in GENERATED:
            files.remove(case["graph"][m]["path"])
        return texts,case,files

    def target(self,s):
        return q.NS+".verified"

    def roots(self,s):
        return q.roots(self.ROW,s["case"][4:])

    def evidence(self,s,texts):
        return dict(controls=self.controls(s),roles=self.endpoints(s),inputs=NORMAL)

    def reports(self,case,s,texts,logs):
        values = super().reports(case,s,texts,logs)
        names = set(values["assumptions"])
        for group in list(self.endpoints(s).values())+list(self.controls(s).values()):
            need(group and all(n in names or n.startswith("projection/") or n==q.FINAL+":blocked-native"
                               for n in group),"unobserved role")
        return values

    def charges(self,s):
        if self.ROW=="binding":
            return {"occurrence-ledger":["Theseus.Framework.Occurrence",q.OP],
                    "binding-projection":["LowerTyped","LowerSource",q.OP],
                    "lookup-laws":["Theseus.Framework.Binding",q.FW+"Check",q.OP]}
        return {"typed-projection":["LowerTyped","LowerSource"],
                "semantics":[q.FW,q.FW+"Target",q.PATH+"EntryStart",ENTRY],
                "cast-laws":[q.FW+"Proof",q.FW+"Target"],
                "stuttering-measure":[q.FW+"Proof",ENTRY,q.OP],
                "certificate":[q.OP]+([q.FW+"Check"] if s["arm"]=="checked-certificate" else [])}

    def prices(self,case,s,texts,raw):
        # These two compiled prerequisites are produced by the separate, metered project.py step.
        current = dict(raw["wholeFiles"])
        for m in GENERATED:
            src = Path(case["graph"][m]["path"])
            same(digest(src),NORMAL[src.name],"projection changed before pricing")
            current[str(src)] = p.n.lex(src.read_text(),".lean")
        result = super().prices(case,s,texts,dict(raw,wholeFiles=current))
        # Label the two separate generated forms and remove machine-local source names from prices.
        stages = result["byStage"]
        for m in GENERATED:
            role = "typedProjection" if m=="LowerTyped" else "nativeProjection"
            stages[role] = {m:stages["prerequisite"].pop(case["graph"][m]["path"])}
        for f in [HEADER,KEY]:
            stages.setdefault("nativeSource",{})[f] = stages["tooling"].pop(f)
        result["tokens"] = {k:sum(d.values()) for k,d in stages.items()}
        same(sum(result["tokens"].values()),result["allTokens"],"disjoint source charges")
        return result


def inputs(project):
    native = [CLI,"import",HEADER,str(project/"LowerSource.lean"),
              "--name","Theseus.Tests.Lowering.program","--include",q.SITE[:-1],"--library","--declarations"]
    return {
        "version":[CLANG,"--version"],
        "dump.json":[CLANG,"-x","c++","--target=x86_64-pc-linux-gnu","-std=c++20","-pedantic-errors",
                     "-ffp-contract=off","-fno-color-diagnostics","-I"+str(ROOT/q.SITE),
                     "-fsyntax-only","-Xclang","-ast-dump=json","--",str(ROOT/HEADER)],
        "import":[*native,"--write"],"fresh":native,
    }


def tool_pins():
    tools = p.n.environment()["tools"]
    return {item:digest(Path(item).resolve(strict=True))
            for item in (CLANG,CLI,sys.executable,tools["lake"]["path"],tools["lean"]["path"])}


def projection_step(folder):
    # The importer asks Lake to typecheck the selected term in the installed project.
    bin_dir = Path(p.n.environment()["tools"]["lake"]["path"]).parent
    return dict(name="project",argv=[sys.executable,"-IB",DRIVER,str(folder/"projection")],
                env=dict(LEAN_NUM_THREADS="1",CLANGXX=CLANG,PATH=f"{bin_dir}:/usr/bin:/bin",
                         LANG="C.UTF-8",TZ="UTC"),
                cwd=str(ROOT),output=str(folder/"projection/manifest.json"))


def parser():
    """Use only Typed and its constructor helpers from the reviewed projection, never the driver."""
    source = (ROOT/DRIVER).read_bytes()
    same(cov.digest(source),SOURCES[DRIVER],"installed projection")
    tree = ast.parse(source)
    names = ["require","ctor","string","opt","shape","Typed"]
    tree.body = [node for node in tree.body if isinstance(node,(ast.ClassDef,ast.FunctionDef)) and node.name in names]
    same([n.name for n in tree.body],names,"typed reader boundary")
    table = dict(json=json,LOOPS=Path(HEADER),KEY=Path(KEY),INPUTS=[Path(HEADER),Path(KEY)])
    exec(compile(tree,DRIVER,"exec"),table)
    return table["Typed"]


def observed(tree,case,kind,typed):
    data = copy.deepcopy(tree)
    i = q.SITES.index(case)
    node = [r for r in data["inner"] if not r.get("isImplicit")][i+1]
    same(node["name"],case.replace("-","_"),"changed Clang function")
    cast = kind=="missing-cast"
    path = [1,1-i]+([2,0] if cast else [4,1,1])
    for edge in path:
        node = node["inner"][edge]
    same(node["kind"],"ImplicitCastExpr" if cast else "ContinueStmt","mutation target")
    if cast:
        child, = node["inner"]
        node.clear()
        node.update(child)
    else:
        node["kind"] = "BreakStmt"
    try:
        typed(data).lean()
    except ValueError as exc:
        expected = "DeclRefExpr, expected ImplicitCastExpr" if cast else "BreakStmt, expected ContinueStmt"
        same(str(exc),"unsupported node "+expected,"specific frontend rejection")
        return dict(path=path,rejected=str(exc))
    raise ValueError("accepted unsupported syntax")


def verified_projection(folder,s,tools,owner_ns):
    project = folder/"projection"
    cmds = inputs(project)
    files = ["commands.json",*NORMAL,"missing-cast.json","unsupported-node.json",
             *cmds,*(f+".stderr" for f in cmds)]
    need(project.resolve(strict=True)==project and project.is_dir(),"indirect projection")
    same(sorted(p.name for p in project.iterdir()),sorted([*files,"manifest.json"]),"projection inventory")
    need(all(p.is_file() and p.stat().st_nlink==1 and not p.is_symlink() for p in project.iterdir()),
         "indirect projection file")
    recorded = {f:dict(bytes=(project/f).stat().st_size,sha256=digest(project/f)) for f in files}
    same({f:recorded[f]["sha256"] for f in NORMAL},NORMAL,"independent normalized inputs")
    current = {**SOURCES,CLANG:tools[CLANG],CLI:tools[CLI]}
    same(replay.read(project/"manifest.json"),dict(schema="theseus.lower/v1",version=VERSION,
         inputs=current,files=recorded),"producer manifest")
    rows = replay.read(project/"commands.json")
    for (name,argv),row in zip(cmds.items(),rows,strict=True):
        same(row,dict(argv=argv,elapsed_ns=intval(row["elapsed_ns"],1),exit=0),"projection command "+name)
        # The pinned Clang treats the selected header as a main translation unit.
        expected = (f"{ROOT/HEADER}:1:9: warning: #pragma once in main file [-Wpragma-once-outside-header]\n"
                    "    1 | #pragma once\n      |         ^\n1 warning generated.\n") if name=="dump.json" else ""
        need((project/(name+".stderr")).read_bytes()==expected.encode(),
             "unexpected projection diagnostic "+name)
    need(sum(r["elapsed_ns"] for r in rows)<=owner_ns,"nested commands exceed projection clock")
    same((project/"version").read_text().splitlines()[0],VERSION,"Clang version")
    for name in ("import","fresh"):
        same((project/name).read_text().splitlines(),
             [f"Checked {HEADER} as Theseus.Tests.Lowering.program in {project/'LowerSource.lean'}"],
             "native result "+name)
    # Project independently from the retained raw dump and repeat the exact negative
    # mutations on the selected function. The stock driver stores both only on sum.
    typed = parser()
    tree = replay.read(project/"dump.json")
    checked = typed(tree)
    need(checked.lean().encode()==(project/"LowerTyped.lean").read_bytes(),"typed projection drift")
    same(checked.nodes,replay.read(project/"nodes.json"),"binding table")
    cases = {}
    for kind in ("missing-cast","unsupported-node"):
        first = observed(tree,"for-sum",kind,typed)
        same(first,replay.read(project/(kind+".json")),"retained rejection")
        cases[kind] = first if s["case"]=="for-sum" else observed(tree,s["case"],kind,typed)
    return dict(files=recorded,commands=rows,controls=cases,site=s["case"],tools=tools)


def price_slot(row,job,stamp,projected,proof,slot,pin,before,start,end):
    need(0<intval(start)<=intval(stamp["startNs"])<intval(stamp["endNs"])<=
         intval(before["startNs"])<intval(before["endNs"])<=intval(end),"owner overlap")
    same(before["command"],key(job),"inner proof stamp")
    inner = proof["elapsed"]
    same(inner["durationNs"],before["endNs"]-before["startNs"],"inner proof duration")
    duration = stamp["endNs"]-stamp["startNs"]
    stages = dict(translation=dict(commands=1,wallNs=duration,userUs=stamp["userUs"],
                                  systemUs=stamp["systemUs"],peakKiB=stamp["peakKiB"]),**inner["stages"])
    elapsed = dict(inner,stages=stages,durationNs=end-start,
                   otherNs=inner["otherNs"]+end-start-duration-inner["durationNs"])
    same(elapsed["otherNs"]+sum(g["wallNs"] for g in stages.values()),end-start,"serial charge")
    return dict(schema="theseus.b1-"+row+"-with-input/1",review=pin,command=key(job),slot=slot,
                startNs=start,endNs=end,project=stamp,projection=projected,inner=before,elapsed=elapsed,
                **{k:proof[k] for k in ("prices","projections","endpoints","controls","observed","missingRoles")})


class Controller(p.Adapter):
    """An outer metered input observation enclosing one complete Adapter comparison.

    Reusing the output basename below the outer directory keeps the inner command,
    environment and owner hash exactly equal to the reviewed job.
    """
    def __init__(self,row):
        self.ROW = row
        self.inner = Proof(row)
        self.base_slots = self.inner.base_slots
        self.location = self.inner.location
        self.sources = self.inner.sources
        self.POLICY,self.SITES,self.ARMS = self.inner.POLICY,self.inner.SITES,self.inner.ARMS
        self.MEASURED,self.AUDIT = self.inner.MEASURED,self.inner.AUDIT
        self.endpoints,self.controls = self.inner.endpoints,self.inner.controls

    def command(self,root,src,slot,system):
        tag = self.ROW+"-"+slot["slot"]
        return self.inner.command(root/tag,src,slot,system)

    def context(self,root,src,slot,job):
        same(job,self.bind(root,src,slot),"input owner")
        folder = root/job["output"]
        self.inner.support()
        for f in [*SOURCES,self.inner.front,SELF,t.SELF,q.SELF]:
            need((ROOT/f).resolve()==ROOT/f,"indirect projection input "+f)
            same(digest(ROOT/f),src["files"][f]["sha256"],"projection source "+f)
        return folder,tool_pins()

    def inspect(self,folder,s,tools,stamp,lo,hi):
        log = folder/"project.log"
        need(log.is_file() and not log.is_symlink() and log.stat().st_nlink==1 and log.stat().st_size==0,
             "unexpected projection stream")
        path = folder/"projection/manifest.json"
        row = p.stage_row(projection_step(folder),log,stamp,lo,hi,digest(path))
        view = verified_projection(folder,s,tools,stamp["endNs"]-stamp["startNs"])
        return dict(**view,owner=row)

    def record(self,folder,src,s,job,pin,tools,stamp,before,lo,hi):
        same(sorted(p.name for p in folder.iterdir() if p.name!="receipt.json"),
             sorted([job["output"],"projection","project.log"]),"owner inventory")
        verified = self.inspect(folder,s,tools,stamp,lo,before["startNs"])
        proof = self.inner.check(folder,src,s,job,pin,before)
        return price_slot(self.ROW,job,stamp,verified,proof,s,pin,before,lo,hi)

    def produce(self,root,src,s,job,pin,invoke,clock=time.monotonic_ns):
        start = clock()
        folder,tools = self.context(root,src,s,job)
        folder.mkdir(mode=0o700)
        stamp = trial = None
        try:
            step = projection_step(folder)
            with (folder/"project.log").open("xb") as stream:
                left = clock()
                result = invoke(dict(step,limits=self.LIMITS.copy()),stream)
                right = clock()
            stamp = dict(result,startNs=left,endNs=right)
            self.inspect(folder,s,tools,stamp,start,right)
            trial = self.inner.produce(folder,src,s,job,pin,invoke,clock)
            end = clock()
            receipt = self.record(folder,src,s,job,pin,tools,stamp,trial,start,end)
            same(self.context(root,src,s,job)[1],tools,"changing tools")
            replay.publish(folder/"receipt.json",receipt)
        except BaseException as exc:
            replay.publish(folder/"failed.json",dict(startNs=start,endNs=clock(),project=stamp,inner=trial,
                                                     error=type(exc).__name__))
            raise
        return dict(command=key(job),startNs=start,endNs=end,exit=0,sha256=digest(folder/"receipt.json"))

    def check(self,root,src,s,job,pin,before):
        folder,tools = self.context(root,src,s,job)
        path = folder/"receipt.json"
        need(path.resolve(strict=True)==path and path.stat().st_nlink==1,"receipt alias")
        receipt = cov.read(path,before["sha256"])
        lo,hi = before["startNs"],before["endNs"]
        same(before,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(path)),"supervisor stamp")
        data = self.record(folder,src,s,job,pin,tools,receipt["project"],receipt["inner"],lo,hi)
        same(data,receipt,"projection receipt")
        same(digest(path),before["sha256"],"changed receipt")
        same(self.context(root,src,s,job)[1],tools,"changed tools")
        return dict(status=self.ROW+"-projection",acceptance=False,newBodyCredits=0,observation=before["sha256"],
                    **{k:data[k] for k in ("slot","elapsed","prices","projections","endpoints","controls","observed",
                                          "projection","missingRoles")})
