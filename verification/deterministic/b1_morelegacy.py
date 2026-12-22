"""Fixed B1 generated-proof stages. Descriptors and authenticated result readers only."""
import ast
from collections import Counter
import json
import os
from pathlib import Path
import re

import b1_current_build as b
import b1_publicroots as p
import b1_drawread as r
from b1_current_build import digest, same
from b1_coverage import key, need
from b1_drawread import ROOT, SEEDS, GROUPS, CHECKER, read

SELF = "verification/deterministic/b1_morelegacy.py"
READER = "verification/deterministic/b1_drawread.py"
SCHEMA = "theseus.b1-generated-roots/1"
GEN = "generator-checks"
PROOFS = ["proof-"+seed for seed in SEEDS]
CAMPAIGNS = ["frozen","fresh"]
OLD = ["replay-"+g for g in (*SEEDS,*GROUPS)]
NEW = ["fresh-replay-"+g for g in GROUPS]
NAMES = [GEN,*PROOFS,"proof-report",*CAMPAIGNS,*OLD,"aggregate",*NEW,"fresh-aggregate"]
KEYS = ["legacy/"+n for n in NAMES]
PREREQ = {
    GEN:[], **{n:[GEN] for n in (*PROOFS,*CAMPAIGNS)}, "proof-report":PROOFS,
    **{n:["proof-"+n[7:] if n[7:] in SEEDS else "frozen"] for n in OLD},
    **{n:["fresh"] for n in NEW},
    "aggregate":[*PROOFS,"frozen",*OLD], "fresh-aggregate":["fresh",*NEW],
}
PINNED = {
    **p.RECIPES,
    CHECKER:"110c125d32e8b5ab5d04497f6e819c30fd9254cfba6945b8add9985efcae255d",
    "scripts/framework_emitter_cost.py":"21bd9e40ceae28ed6f1c574a7686fb8609c38c136bac29ed2f7ccee7c73e0981",
    "tests/framework_emitter_cost.py":"5218edb8f4968af511ec988b855a2b91a606b051dedc1e297f6a87b9ac7c2ce3",
    "scripts/framework_draws.py":"8d3804d7c716e43e99512e687ba31d033f7fbbae58c50ec47e50e5f7e551634a",
    "fuzz/proof_campaign.py":"0461ecfc9235d227db8d8786ca05fe4012e51e00f659fd0b9279565e79c557eb",
    "fuzz/proof_report.py":"461cfaa8e2d0b7b95513ea3410ee601765f4104a8ac3bfeb3f2a042922c3e1f4",
    "fuzz/framework_campaign.py":"883f4a63419e8f2d796d6a70e5473142f447f6974346a8be12247cfc4a652aa7",
    r.INSPECT:"ed73482d98c5c8fd37c9a88922eb03d739d953f24e5968b7cb726ac28fb3c875",
}
PY = ["python3","-B"]


def base(root,name):
    return root/("legacy-"+name)


def recipe(root,name,inputs=None):
    """Without inputs, return only the stable first command (prefix for tempfile users)."""
    need(name in NAMES,"generated stage")
    out = base(root,name)
    env = p.steps(root,"ordinary")[0]["env"]
    steps = []
    def cmd(*argv,**extra):
        i = len(steps)
        local = dict(env,TMPDIR=str(out/"tmp"),EPHYRA_REGRESSIONS_DIR=str(out/f"regressions-{i}"),**extra)
        steps.append(dict(argv=list(map(str,argv)),cwd=str(ROOT),log=f"{i:03d}.log",env=local))
    if name==GEN:
        rust = ["--manifest-path","fuzz/Cargo.toml"]
        cmd("cargo","fmt",*rust,"--","--check")
        cmd("cargo","clippy",*rust,"--locked","--all-targets","--","-D","warnings")
        cmd(*PY,"fuzz/proof_campaign.py","--check")
        cmd(*PY,"scripts/framework_draws.py")
    elif name in PROOFS:
        seed = name[6:]
        cmd(*PY,"fuzz/proof_campaign.py",*(["--boundaries"] if seed=="20261219" else []),
            EPHYRA_SEED=seed,EPHYRA_TESTS=str(SEEDS[seed]))
    elif name=="proof-report":
        cmd(*PY,"fuzz/proof_report.py",*([inputs[n] for n in PROOFS] if inputs is not None else []))
    elif name in CAMPAIGNS:
        mode = ["--frozen"] if name=="frozen" else ["--seed",str(r.FRESH),"--tests","6"]
        for act in ("run","check"):
            cmd(*PY,"fuzz/framework_campaign.py",act,out/"campaign",*mode)
    elif name in OLD+NEW:
        tail = [] if inputs is None else [inputs[PREREQ[name][0]],out/"checked"]
        cmd(*PY,CHECKER,"cases",*tail)
    else:
        fresh = name=="fresh-aggregate"
        paths = [base(root,n)/"checked" for n in (NEW if fresh else OLD)]
        cmd(*PY,CHECKER,"fresh",out/"checked",*paths,*([] if fresh else ["--require-framework","--require-launch"]))
        if not fresh and inputs is not None:
            cmd(*PY,"tests/framework_emitter_cost.py")
            for act in ("write","check"):
                cmd(*PY,"scripts/framework_emitter_cost.py",act,out/"emitters.json",
                    "--campaign",base(root,"frozen")/"campaign","--legacy",*[inputs[n] for n in PROOFS],
                    "--checked",*paths)
    return steps if inputs is not None else steps[:1]


def reservation(src,name):
    item = dict(policy=key([p.c.policies()[0]["plan_sha256"],name]),lane="serial",revision=src["commit"])
    return dict(keys=["legacy/"+name],lane="serial",revision=src["commit"],condition=None,policy=key([item]))


def bind(root,src,name):
    step, = recipe(root,name)
    return dict(**reservation(src,name),output=base(root,name).name,argv=step["argv"],env=step["env"])


def sources(root,src):
    need(root.is_absolute() and root.resolve()==root and not root.is_relative_to(ROOT) and
         not set(":\r\n\\").intersection(str(root)) and Path.cwd()==ROOT,"external workspace")
    for location,name in ((__file__,SELF),(r.__file__,READER),(p.__file__,p.SELF),(b.__file__,b.SELF)):
        need(Path(location).resolve()==ROOT/name,"shadowed reader")
    for f in (SELF,READER,p.SELF,b.SELF,"lean-toolchain","docs/LogicVersion.sha256",*PINNED):
        actual = digest(ROOT/f)
        same(actual,src["files"][f]["sha256"],"source "+f)
        if f in PINNED:
            same(actual,PINNED[f],"reviewed public recipe")
    same(src["files"][r.MANIFEST]["sha256"],r.PIN,"draw pin")


def jobs(root,src,reserved):
    sources(root,src)
    same(reserved[b.KEY],b.reservation(src),"current build")
    result = []
    for name,k in zip(NAMES,KEYS,strict=True):
        same(reserved[k],reservation(src,name),"reserved key "+k)
        result.append(bind(root,src,name))
    return result


def inventory(out,name):
    need(out.is_dir() and out.resolve(strict=True)==out,"stage directory")
    n = 4 if name in (GEN,"aggregate") else 2 if name in CAMPAIGNS else 1
    dirs = {"tmp",*("regressions-"+str(i) for i in range(n))}
    files = {"commands.json",*(f"{i:03d}.log" for i in range(n))}
    if name in CAMPAIGNS:
        dirs.add("campaign")
    if name in OLD+NEW+["aggregate","fresh-aggregate"]:
        dirs.add("checked")
    if name=="aggregate":
        files.add("emitters.json")
    same(sorted(p.name for p in out.iterdir() if p.name!="receipt.json"),sorted(dirs|files),"stage roots")
    hashes = {}
    for f in out.rglob("*"):
        rel = f.relative_to(out).as_posix()
        if rel=="receipt.json":
            continue
        if f.is_symlink():
            need(name in PROOFS+CAMPAIGNS and f.name in (".lake","lean-toolchain","lakefile.toml","lake-manifest.json")
                 and rel.startswith("tmp/" if name in PROOFS else "campaign/") and
                 os.readlink(f)==str(ROOT/f.name),"indirect product")
            hashes[rel] = ["link",os.readlink(f)]
        elif f.is_dir():
            hashes[rel] = None
        else:
            need(f.is_file() and f.stat().st_nlink==1,"aliased output")
            hashes[rel] = digest(f)
    need(all(hashes[f] is None for f in dirs) and all(type(hashes[f]) is str for f in files),"stage layout")
    return hashes


def generated(out,name,group=None):
    if name in PROOFS:
        tmp = out/"tmp"
        path = Path((out/"000.log").read_text().splitlines()[0])
        need(path.parent==tmp and re.fullmatch(r"theseus-proofs-[a-z0-9_]+",path.name),"launch directory")
    else:
        need(name in CAMPAIGNS and group in GROUPS,"generator owner")
        tmp = out/"campaign"/group
        path, = [f for f in tmp.iterdir() if f.is_dir()]
    need(path.resolve(strict=True)==path and path.is_dir(),"wrong run directory")
    return path


def predecessor(root,src,review,current,stage,approved,lo):
    """Before dispatch re-pin the actual same-run input bytes and checked predecessor."""
    job = bind(root,src,stage)
    folder = base(root,stage)
    need(approved["schema"]==SCHEMA and approved["status"]=="checked-observations","not a checked result")
    receipt = p.c.read(folder/"receipt.json",approved["observation"])
    for f in ("result","command","stage","review","revision","tree","endNs","build"):
        same(receipt[f],approved[f],"authenticated predecessor "+f)
    same([receipt[f] for f in ("schema","command","stage","review","revision","tree","build","exit")],
         [SCHEMA,key(job),stage,review,src["commit"],src["tree"],current["observation"],0],"earlier scope")
    need(type(receipt["endNs"]) is int and current["endNs"]<=receipt["startNs"]<receipt["endNs"]<=lo,
         "predecessor time")
    same(receipt["artifacts"],key(inventory(folder,stage)),"changed prerequisite "+stage)
    return receipt


def dispatch(root,src,job,review,current,prior,lo):
    """Return the full command vector only after validating all direct prerequisite barriers."""
    sources(root,src)
    name = job["output"].removeprefix("legacy-")
    same(job,bind(root,src,name),"reservation identity")
    need(type(lo) is int and re.fullmatch("[0-9a-f]{64}",review) and
         re.fullmatch("[0-9a-f]{64}",current["observation"]) and
         current["schema"]==b.SCHEMA and current["status"]=="checked-observations" and
         type(current["endNs"]) is int and current["endNs"]<=lo,"current build boundary")
    same(current["command"],key(b.bind(root,src,b.reservation(src))),"build identity")
    same([current[f] for f in ("revision","tree","review")],[src["commit"],src["tree"],review],"build handoff")
    cli = current["result"]["cli_sha256"]
    for file in (root/b.OUTPUT/"theseus",ROOT/b.CLI):
        same(digest(file),cli,"pinned executable")
    if name in PROOFS+CAMPAIGNS:
        # The public proof_origin recipe requires a detached source before generation.
        head = ROOT/".git"/"HEAD"
        need(head.resolve(strict=True)==head and re.fullmatch("[a-f0-9]{40}",src["commit"]) and
             head.read_text().strip()==src["commit"],"generation requires matching detached B1 checkout")
    same(digest(ROOT/r.MANIFEST),r.PIN,"input manifest")
    same(sorted(prior),sorted(PREREQ[name]),"prerequisite set")
    previous = current["endNs"]
    inputs = {}
    for n in PREREQ[name]:
        receipt = predecessor(root,src,review,current,n,prior[n],lo)
        need(previous<=receipt["startNs"],"predecessor barrier")
        previous = receipt["endNs"]
        for first in PREREQ[n]:
            if first in prior:
                same(receipt["predecessors"][first],prior[first]["observation"],"split producer identity")
        if n in PROOFS:
            inputs[n] = generated(base(root,n),n)
        elif n in CAMPAIGNS and name in OLD+NEW:
            inputs[n] = generated(base(root,n),n,name.split("replay-")[1])
    steps = recipe(root,name,inputs)
    same(steps[0]["argv"][:len(job["argv"])],job["argv"],"bound command prefix")
    return steps


def control_names():
    # Only decode the literal inventory in the pinned script. Never import an old driver.
    source = ROOT/"scripts/framework_accept_plan.py"
    same(digest(source),PINNED["scripts/framework_accept_plan.py"],"control policy")
    names, = [ast.literal_eval(d.value) for d in ast.parse(source.read_bytes()).body
              if isinstance(d,ast.Assign) and isinstance(d.targets[0],ast.Name)
              and d.targets[0].id=="CONTROL_NAMES"]
    same(sorted(names),sorted(r.DENOM),"control families")
    return {k:v.split() for k,v in names.items()}


def version(cli,src):
    return dict(cli=cli,revision=src["commit"],ephyra="0.0.1")


def generators(logs,frozen):
    families = re.findall(r"^(\w+) generator, shrinker, diversity and replay passed$",logs[2],re.M)
    same(sorted(families),sorted(r.DENOM),"generator controls")
    need(logs[3].splitlines().count("309 inputs, 308 sources, 138 family shapes")==1,"manifest check")
    return dict(families=families,draws=len(frozen))


def launch(src,cli,folder,expected):
    same(digest(folder/"theseus"),cli,"proof CLI")
    controls = control_names()
    head,rows = r.inputs(folder,True)
    versions = dict(**version(cli,src),api=src["files"]["docs/LogicVersion.sha256"]["sha256"])
    count,witnesses = 0,0
    for job,x,m in zip(rows,read(folder/"results.json"),expected,strict=True):
        family = m["family"]
        point = m["index"] if m["kind"]=="edge" else r.point(m)
        same([{k:x["versions"][k] for k in versions},x["kind"],x["point"],x["case"]["family"],x["case"]],
             [versions,m["kind"],point,family,job["case"]],"seed input")
        same(job["point"],r.point(m),"seed plan")
        same([x["case"][k] for k in ("shape","n","k")],[int(m[k]) for k in ("shape","n","k")],"shape")
        same([x["sha256"],key(x["spec"]),p.c.digest(x["structure"].encode())],
             [m[k+"_sha256"] for k in ("source","spec","structure")],"generated payload")
        same(digest(folder/job["directory"]/"case.cpp"),x["sha256"],"generated C++")
        need(x["stage"]=="complete" and x["after"]=="pass" and len(x["native"])==4 and "error" not in x,
             "failed generated case")
        want = controls[family] if m["kind"]=="draw" and m["index"]=="0" else []
        same(x["controls"],want,"negative controls")
        count += len(want)
        need(type(x["witnesses"]) is int and x["witnesses"]==len(x["spec"]["allowed"])>0,"witnesses")
        witnesses += x["witnesses"]
    same(count,71,"seed controls")
    return dict(cases=len(rows),origin=versions,controls=count,witnesses=witnesses,plan=head)


def totals(prior,log):
    same([sum(v["result"][k] for v in prior.values()) for k in ("cases","controls","witnesses")],
         [309,213,339],"seed totals")
    totals = ["all 309 308 138 339 213","native 1236 header links 201",
              "complete sequential 288 of which coalesced 78",
              "scheduled FIFO paths 34 exhaustive FIFO cases 4 histories 36"]
    need(all(log.splitlines().count(s)==1 for s in totals),"proof report")
    return dict(cases=309,witnesses=339,controls=213,native=1236)


def campaign_rows(data,frozen,fresh):
    expected = dict.fromkeys(r.DENOM,6) if fresh else r.DENOM
    total = sum(expected.values())
    same(sorted(data["parts"]),sorted(GROUPS),"campaign groups")
    same([data[k] for k in ("families","complete_frozen","planned")],
         [expected,not fresh,total],"campaign scope")
    same([data["totals"][k] for k in ("passed","native")],[total,4*total],"campaign totals")
    observed = {}
    for group,report in data["parts"].items():
        rows = report["records"]
        n = sum(v for f,v in expected.items() if r.group(f)==group)
        same([report[k] for k in ("planned","passed","complete_frozen","native")],
             [n,n,not fresh,4*n],"group results")
        same(len(rows),n,"group rows")
        for row in rows:
            k = row["family"],row["point"]
            need(k not in observed and r.group(k[0])==group,"duplicate or misrouted draw")
            values = [row[f+"_sha256"] for f in ("source","spec","structure")]
            need(all(re.fullmatch("[0-9a-f]{64}",v) for v in values) and type(row["audited"]) is int
                 and row["audited"]>0 and r.positive(row.get("wall_s",row.get("elapsed"))),"record evidence")
            if group in ("scalar","guard"):
                first = dict(caller=True)
                if group=="guard":
                    first["client"] = True
                    same([row["cut_class"],row["body_class"]],["assisted"]*2,"guard class")
                else:
                    first["implementation"] = True
                    if k[0]=="loop":
                        first["increment"] = True
                    same(row["body_class"],"annotated" if k[0]=="loop" else "specification-only","body class")
                same(row["first"],first,"first attempt")
            else:
                same(row["automatic_client"],k[0] not in ("mini","dynamic","refarray"),"automation class")
            observed[k] = [row["origin"],*values]
    if fresh:
        same(sorted(observed),sorted((f,f"{r.FRESH}:{i}") for f in expected for i in range(6)),"new keys")
        need(all(v[0]=="draw" for v in observed.values()),"fresh origin")
    else:
        for f in frozen:
            same(observed.get((f["family"],r.point(f))),[f["kind"],f["source_sha256"],f["spec_sha256"],
                 f["structure_sha256"]],"public input identity")
        same(data["searches"],dict(depth_first=210,coalesced=78,concurrent=21,exhaustive_concurrent=4,
                                   scheduled_histories=34),"frozen searches")
    return observed


def framework(out,name,src,cli,logs,frozen):
    path = out/"campaign"
    fresh = name=="fresh"
    files = {p:meta["sha256"] for p,meta in src["files"].items()
             if p in (r.MANIFEST,"lake-manifest.json","Theseus.lean") or
             (p.split("/")[0] in ("fuzz","Theseus","scripts","tests")
              and p.endswith((".lean",".rs",".py")) and "target" not in Path(p).parts)}
    same(read(path/"inputs.json"),dict(files=files,cli=cli,point=None,seed=r.FRESH if fresh else None,
                                       tests=6 if fresh else None),"campaign source pins")
    data = read(path/"report.json")
    observed = campaign_rows(data,frozen,fresh)
    for group,driver in r.DRIVERS.items():
        base = path/group
        run = generated(out,name,group)
        same(digest(run/"theseus"),cli,"campaign CLI")
        origin = version(cli,src)
        actual = read(run/"versions.json")
        same({k:actual[k] for k in origin},origin,"campaign provenance")
        command = read(base/"command.json")
        need(r.positive(command["wall_s"]),"group clock")
        flag = "--frozen" if not fresh else "--draw" if group=="scalar" else "--direct"
        same(command,dict(argv=["-B","fuzz/"+driver+".py",flag],status=0,wall_s=command["wall_s"]),"driver")
        report = data["parts"][group]
        same(read(base/"report.json"),report,"driver report")
        _,plan = r.inputs(run,False)
        same(sorted((row["family"],row["point"]) for row in plan),
             sorted(k for k in observed if r.group(k[0])==group),"driver inputs")
        for row in plan:
            same(digest(run/row["directory"]/"case.cpp"),observed[row["family"],row["point"]][1],"driver C++")
    short = {k:v for k,v in data.items() if k!="parts"}
    suffix = json.dumps(short,indent=2,sort_keys=True)+"\n"
    for log in logs:
        need(log.endswith(suffix),"campaign acknowledgment")
        same(re.findall(r"^(\w+) (\d+) validated$",log,re.M),
             [(g,str(data["parts"][g]["passed"])) for g in GROUPS],"group checks")
    return dict(groups={g:data["parts"][g]["passed"] for g in GROUPS},
                report=digest(path/"report.json"),cases=short["planned"],totals=short["totals"])


def emitters(out,root,paths,logs):
    same(logs[1].strip(),"emitter controls passed","emitter controls")
    report = r.parse(logs[2].encode())
    same(report,r.parse(logs[3].encode()),"emitter readback")
    path = out/"emitters.json"
    data = read(path)
    campaign = base(root,"frozen")/"campaign"
    same([data["schema"],data["manifest"],data["inputs_sha256"],data["report_sha256"],
          data["replay_bound"],report["replay_bound"]],
         [1,r.PIN,digest(campaign/"inputs.json"),digest(campaign/"report.json"),True,True],"emitter roots")
    for k in ("combined_emitters","additional_emitters"):
        same(data[k],report[k],"emitter price")
    for arm,uses,files,imports,labels,dirs in (("launch",856,842,309,SEEDS,paths[:3]),
                                                ("framework",2144,1952,310,GROUPS,paths[3:])):
        detail = data[arm]
        totals = report[arm]
        same(detail["totals"],totals,"arm totals")
        same(sorted(detail["families"]),sorted(r.DENOM),"family set")
        same([detail["coverage"]["full"],detail["coverage"]["by_family"]],[True,r.DENOM],"coverage")
        same([totals["cases"],len(detail["rows"]),totals["distinct_cpp"],totals["uses"]["files"],
              totals["generated"]["files"],len(detail["modules"]),totals["translation_subset"]["files"]],
             [309,309,308,uses,files,files,imports],"emitter denominator")
        need(totals["emitters"]["tokens"]>0,"missing source price")
        same(sorted(detail["archives"]),sorted(labels),"replay links")
        for label,folder in zip(labels,dirs,strict=True):
            same(detail["archives"][label]["replay_sha256"],digest(folder/"summary.json"),"replay binding")
    same(data["combined_emitters"]["tokens"],report["launch"]["emitters"]["tokens"]+
         data["additional_emitters"]["tokens"],"emitter overlap")
    return dict(sha256=digest(path),report=report)


def outcome(root,name,src,cli,prior,logs,frozen):
    out = base(root,name)
    if name==GEN:
        return generators(logs,frozen)
    if name in PROOFS:
        return launch(src,cli,generated(out,name),[f for f in frozen if f["seed"]==name[6:]])
    if name=="proof-report":
        return totals(prior,logs[0])
    if name in CAMPAIGNS:
        return framework(out,name,src,cli,logs,frozen)
    if name in OLD+NEW:
        dep, = PREREQ[name]
        group = name.split("replay-")[1]
        payload = prior[dep]["result"]
        launch_kind = dep in PROOFS
        folder = generated(base(root,dep),dep,group)
        return r.cases(out/"checked",folder,launch_kind,
                       payload["cases"] if launch_kind else payload["groups"][group],logs[0])
    fresh = name=="fresh-aggregate"
    paths = [base(root,n)/"checked" for n in (NEW if fresh else OLD)]
    result = r.aggregate(out/"checked",paths,frozen,fresh,logs[0])
    if not fresh:
        result["emitters"] = emitters(out,root,paths,logs)
    return result


def supervisor(root,src,job,review,current,prior,lo,hi):
    """In-memory receipt reconstruction for both producer and independent reviewer."""
    steps = dispatch(root,src,job,review,current,prior,lo)
    name = job["output"].removeprefix("legacy-")
    out = base(root,name)
    hashes = inventory(out,name)
    commands = p.c.read(out/"commands.json",hashes["commands.json"])
    costs = p.commands(steps,commands,hashes,lo,hi)
    logs = p.read_logs(out,steps,hashes)
    result = outcome(root,name,src,current["result"]["cli_sha256"],prior,logs,r.manifest(src))
    return dict(schema=SCHEMA,command=key(job),stage=name,review=review,revision=src["commit"],tree=src["tree"],
                startNs=lo,endNs=hi,exit=0,cwd=str(ROOT),build=current["observation"],commands=hashes["commands.json"],
                predecessors={k:prior[k]["observation"] for k in PREREQ[name]},
                artifacts=key(hashes),costs=costs,result=result)


def check(root,src,job,review,before,current,prior):
    out = root/job["output"]
    name = job["output"].removeprefix("legacy-")
    same(job,bind(root,src,name),"approved descriptor")
    path = out/"receipt.json"
    need(path.stat().st_nlink==1,"receipt alias")
    receipt = p.c.read(path,before["sha256"])
    lo,hi = before["startNs"],before["endNs"]
    same(before,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(path)),"supervisor stamp")
    same(receipt,supervisor(root,src,job,review,current,prior,lo,hi),"stage evidence")
    same(digest(path),before["sha256"],"receipt drift")
    return dict(**receipt,status="checked-observations",observation=before["sha256"],acceptance=False)
