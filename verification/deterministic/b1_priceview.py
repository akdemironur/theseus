"""Read only the retained paired stress, comparison meter and effort outputs."""
import ast
import json
import math
from pathlib import Path
import re
from types import ModuleType, SimpleNamespace

import b1_panel as panel
from b1_panel import ROOT, INV, METER, PLAN, LEGACY, PASSES, fields, need, key, read, bytes_at, same
from b1_current_build import digest, CLI, LEAN, prefix, dependency_roots

SELF = panel.BASE + "b1_priceview.py"
STRESS = "scripts/framework_stress.py"
AXIOMS = "scripts/axiom_report.py"
COST = "scripts/framework_cost.py"
SHARED = "scripts/framework_shared.py"
SCOPE = "verification/inventory.py"
RANGES = "verification/Ranges.lean"
POLICY = "verification/cost-policy.json"
PILOT = "verification/measurement-direct.json"
BEFORE = "verification/baseline-effort.json"
CALIBRATE = "tests/framework_cost.py"
PIN = {
    STRESS:"58bf50fd6886c4f6249d1c5de433c49d6bcb9b14b79d9b8e7ab501d83138b21d",
    AXIOMS:"12b8eb78c916c9471cf743413a817c129509c5d8658054cefaee35c3a047856a",
    METER:"bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
    COST:"0fe5a81912b3d3f210438cfb9433b30e9b1d677be527cb40083fdea8c9b32125",
    SHARED:"31b7a59e60eca13491aa9e5a95db474ff8b66461a04aae8a299a61797625f3de",
    SCOPE:"4cd56efa9fc1a56786af2f7f17ccb7b7d29bcb727514537cfd045cae096a4313",
    RANGES:"c302c3eab4b83b0a222c335a7f778619d65b4c3bd4a3cd5a8a93ed2fddc970a3",
    CALIBRATE:"ff7d1a74afb9918f5a60c7052e27947aff6a7a6571eb814bee98cf4da2f4e0f1",
}


def local(path, **bindings):
    """Only reviewed local sources. Omit drivers, writers, external imports and path setup."""
    code = bytes_at(ROOT/path)
    same(panel.digest(code),PIN[path],"local reader")
    classes = (ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef)
    skip = {"main","run","write","machine","execute","environment","build_overlay","dependencies"}
    deps = {"os","subprocess","framework_cost","framework_measure","axiom_report","inventory","selection"}
    tree = ast.parse(code)
    body = []
    for node in tree.body:
        if not isinstance(node,classes):
            continue
        if isinstance(node,ast.Import) and any(i.name in deps for i in node.names):
            continue
        if isinstance(node,ast.ImportFrom) and node.module in deps:
            continue
        if isinstance(node,ast.FunctionDef):
            if node.name in skip or (path == SCOPE and node.name not in ("closure","lines","scope","role")):
                continue
            if path == COST and node.name == "query":
                # Preserve query construction. Replace the entire write/process tail.
                same(ast.unparse(node.body[4]),"(out / 'Query.lean').write_text(text)","query boundary")
                node.body = node.body[:4] + ast.parse("def f(): return consume(out, names, text)").body[0].body
        elif path == SCOPE and isinstance(node,ast.Assign):
            continue
        body.append(node)
    tree.body = body
    mod = ModuleType(path)
    mod.__file__ = str(ROOT/path)
    mod.__dict__.update(bindings)
    exec(compile(tree,mod.__file__,"exec"),mod.__dict__)
    mod.read = read
    return mod


def meter(env):
    m = local(METER,os=SimpleNamespace(environ=env))
    same([m.SECONDS,m.HEARTBEATS],[240,25_000_000],"budgets")
    return m


def pretty(data):
    return json.dumps(data,sort_keys=True,indent=2,allow_nan=False)+"\n"


def printed(path,data):
    same(read(path),data,path.name)
    need(bytes_at(path)==pretty(data).encode(), "noncanonical "+path.name)


def machine(folder,project,cli,head=None):
    info = read(folder/"machine.json")
    extra = " head lean_path toolchain heartbeats" if head else ""
    fields(info,"cli cli_sha256 tools platform cpu cpus python threads stage_timeout_s memory_bytes pins"+extra)
    same([info[k] for k in ("cli","cli_sha256","threads","stage_timeout_s","pins")],
         [str(cli),digest(cli),1,240,digest(project/"lake-manifest.json")],"CLI, budget or pins")
    same(sorted(info["tools"]),["clang++-22","lake","lean"],"tools")
    need(all(type(info[f]) is int and info[f]>0 for f in ("cpus","memory_bytes")) and
         all(type(s) is str and s for s in [info["cpu"],info["platform"],info["python"],*info["tools"].values()]),
         "machine inventory")
    if head:
        same([info["head"],info["toolchain"],info["heartbeats"]],[head,LEAN,25_000_000],"build identity")
        paths = info["lean_path"].split(":")
        deps = dependency_roots()
        roots = [deps["Qq"],deps["batteries"],deps["iris"],ROOT]
        expected = [str(root/panel.LIB) for root in roots]+[str(prefix()/"lib/lean")]
        same(paths,expected,"Lean search order")
    return info


def stages(folder,recipes,control=False):
    rows = read(folder/"stages.json")
    result = []
    for item,row in zip(recipes,rows,strict=True):
        data = panel.stage_view(folder,item,row)
        name = data["stage"]
        same([data["code"],data["timeout"]],[int(control and name=="control"),False],"unexpected stage status")
        same(row["log"],digest(folder/(name+".log")),"stage output")
        if item[2]:
            file = folder/item[2]
            same([digest(file),file.stat().st_size],[row["artifact"],data["bytes"]],"artifact")
        result.append(data)
    need(result and result[-1]["stage"]==("control" if control else "audit"),"terminal stage")
    return result


def envelope(seconds,run):
    need(type(seconds) in (int,float) and math.isfinite(seconds) and
         0<seconds*1e9<=run["endNs"]-run["startNs"], "nested work outside command clock")


def paired(request,folder,driver,logs,run):
    expected = [(a,n,r) for a in ("updates","depth","calls","live")
                for n in (1,2,4,8,16) for r in ("first","warm")]
    rows,charges,output = [],[],[]
    names = []
    for case,(a,n,r) in zip(request["recipes"],expected,strict=True):
        label = f"{a}-{n:02}-{r}"
        body = a in ("updates","depth")
        same([case[k] for k in ("name","axis","size","repetition","target")],
             [label,a,n,r,"body" if body else "client"],"paired cell")
        names.append(label)
        path = folder/label
        row = driver.trial(path,case)
        same([row["status"],row["failure"]],["proved and witnessed",None],"stress status")
        phases = stages(path,driver.stages(body),True)
        same(len(phases),14 if body else 13,"stress stages")
        same([x["stage"] for x in phases if x["stage"].startswith("replay-")],
             ["replay-proof","replay-all"],"both replay roots")
        proof, = [x for x in phases if x["stage"]=="proof"]
        sample = proof["sampledHb"]
        need(row["profile_units"] is sample is None or
             (sample is not None and math.isclose(row["profile_units"],sample,rel_tol=1e-12)),"proof profile")
        goal = (path/"control.log").read_text(errors="replace").rsplit("⊢",1)[-1]
        need(re.search(r"(?<!\d)"+str(case["answer"]+1)+r"(?!\d)",goal),"changed answer control")
        charges.append(dict(cell=label,details=phases))
        output.append(f'{label} {row["status"]}  {round(row["elapsed"],3)}\n')
        rows.append(row)
    same(sorted(p.name for p in folder.iterdir()),sorted(names+[
        "machine.json","plan.json","summary.json","summary.md"]),"paired inventory")
    envelope(sum(r["elapsed"] for r in rows),run)
    report = driver.report(rows,"paired")
    table = driver.table(report)
    printed(folder/"summary.json",report)
    need(bytes_at(folder/"summary.md")==table.encode(),"table drift")
    same(logs,["".join(output)+table+"\n"]*2,"paired command streams")
    return dict(measurements=len(rows),summary=key(report),batches=report["batches"],charges=charges)


def stress(out,env,revision,logs,run):
    folder = out/"paired"
    m = meter(env)
    driver = local(STRESS,M=m,ROOT=ROOT,digest=m.digest,check=m.check,
                   check_axioms=local(AXIOMS).check_axioms)
    info = machine(folder,ROOT,ROOT/CLI,revision)
    request = driver.plan("paired")
    printed(folder/"plan.json",request)
    return dict(host=info,plan=key(request),**paired(request,folder,driver,logs,run))


def measured(folder,plan,report,logs,run,reader):
    printed(folder/"summary.json",report)
    same(logs,[pretty(report)]*2,"meter command streams")
    names = [f"{i:03}-0-{label}" for i in range(27) for label in PASSES]
    same(sorted(f.name for f in folder.iterdir()),sorted([
        *names,"machine.json","inputs.json","summary.json"]),"meter inventory")
    cells = [(case["id"],case["target"]) for case in plan["cases"]]
    same([len(cells),len(set(cells)),len({i for i,_ in cells}),report["scope"],
          report["eligible"]["completed_tasks"]],[27,27,21,"comparison",21],"comparison denominator")
    charges = []
    for j,(name,row) in enumerate(zip(names,report["rows"],strict=True)):
        case = plan["cases"][j//2]
        attempt, = case["attempts"]
        same([row[k] for k in ("id","target","pass","attempt","eligible","outcome","failure","class")],
             [*cells[j//2],PASSES[j%2],0,True,"complete proof",None,attempt["class"]],"comparison cell")
        path = folder/name
        phases = stages(path,reader.commands(case,attempt))
        same(row["wall_s"],sum(s["wall_s"] for s in phases),"meter stage arithmetic")
        charges.append(dict(folder=name,evidence=digest(path/"stages.json"),audit=digest(path/"Trial.lean"),
                            id=case["id"],target=case["target"],details=phases))
    envelope(sum(r["wall_s"] for r in report["rows"]),run)
    return dict(summary=key(report),eligible=report["eligible"],charges=charges)


def comparison(out,env,planfile,logs,run):
    folder = out/"runs"
    m = meter(env)
    plan,inv = read(ROOT/planfile),read(ROOT/INV)
    host = machine(folder,m.ROOT,Path(env["THESEUS"]))
    report = m.measure(plan,inv,folder,False)
    return dict(host=host,inputs=digest(folder/"inputs.json"),**measured(folder,plan,report,logs,run,m))


def term_data(folder,names,text):
    """Parse the pinned emitter's two ordered JSONL record classes, never the submitted source."""
    need(bytes_at(folder/"Query.lean")==text.encode(),"changed dependency query")
    graph,parents = {},{}
    def file(mod):
        need(type(mod) is str and re.fullmatch(r"Theseus(?:\.[\w']+)*",mod),"module path")
        return mod.replace(".","/")+".lean"
    for line in bytes_at(folder/"terms.jsonl").decode().splitlines():
        row = json.loads(line)
        need(type(row) is list and len(row) in (2,6) and type(row[-1]) is list and
             all(type(dep) is str and dep for dep in row[-1]),"dependency row")
        if len(row)==2:
            mod,deps = row
            f = file(mod)
            need(not graph and f not in parents,"module inventory")
            parents[f] = [file(dep) for dep in deps if dep.startswith("Theseus.")]
        else:
            name,mod,kind,a,b,deps = row
            f = file(mod)
            need(f in parents and type(name) is str and name and name not in graph and
                 kind in ("theorem","inductive","definition") and type(a) is type(b) is int and
                 ((a==b==0) or 0<a<=b),"declaration inventory")
            graph[name] = f,kind,a,b,deps
    need(all(f in parents for deps in parents.values() for f in deps),"missing module")
    seen,todo = set(),list(names)
    while todo:
        name = todo.pop()
        if name not in seen:
            need(name in graph,"missing charged term")
            seen.add(name)
            todo.extend(graph[name][-1])
    need(seen and seen==graph.keys(),"extra or absent terms")
    return graph,parents


def calibration(log):
    marker = "Reference body and client declaration charges reproduced\n"
    need(log.count(marker)==1 and re.fullmatch(r"\.{5}\n-{70}\nRan 5 tests in [0-9]+\.[0-9]+s\n\nOK\n",
                                               log.replace(marker,"")),"calibration controls")


def effort(out,env,logs):
    folder = out/"cost"
    expected = "Query.lean terms.jsonl inputs.json effort.json spans.json replacement.json supplemental.json coverage.json"
    same(sorted(p.name for p in folder.iterdir()),sorted(expected.split()),"cost inventory")
    m = meter(env)
    policy = read(ROOT/POLICY)
    before = Path(env["THESEUS_BASELINE"])
    files = dict(plan=PLAN,policy=POLICY,inventory=INV,meter=METER,scope=SCOPE,ranges=RANGES,driver=COST)
    printed(folder/"inputs.json",{tag:digest(ROOT/k) for tag,k in files.items()})
    cost = local(COST,meter=m,launch=local(SCOPE),consume=term_data)
    m.write = printed  # Compare each expected product in place.
    report = cost.compute(read(ROOT/PLAN),before,policy,folder)
    printed(folder/"effort.json",report)
    same(logs[0],pretty(report["replacement"]["matched"]),"reported replacement")
    calibration(logs[1])
    spans = read(folder/"spans.json")["costs"]
    pilot = read(ROOT/PILOT)["charges"]["costs"]
    for k in ("reference.body","reference.client"):
        need(cost.expand(spans[k])==cost.expand(pilot[k]),"calibration lines")
    original = m.effort(read(ROOT/INV),before)
    same(logs[2],pretty(original),"baseline command")
    need(logs[2].encode()==bytes_at(ROOT/BEFORE),"baseline reference")
    medians = {}
    for mode,log in zip(("spans","replacement"),logs[3:5],strict=True):
        view = report[mode]
        same(view["before"],original,"frozen denominator")
        same(log,pretty(view),"effort command")
        same(len(view["matched"]["tasks"]),21,"matched denominator")
        medians[mode] = {k:r["median"] for k,r in view["matched"]["family"].items()}
    shared = local(SHARED,cost=cost,INVENTORY=m.INVENTORY,ROOT=ROOT,check=m.check,digest=m.digest,
                   strip_comments=m.strip_comments,read=read,WORD=m.WORD).summarize(folder)
    same(logs[5],pretty(shared),"shared charges")
    return dict(effort=key(report),medians=medians,shared=shared["totals"],modules=len(shared["modules"]),
                terms=digest(folder/"terms.jsonl"),query=digest(folder/"Query.lean"))
