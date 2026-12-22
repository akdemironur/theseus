"""Legacy priced observations at B1. Pure descriptors and sealed raw result validation."""
from pathlib import Path
import re

import b1_publicroots as public
import b1_morelegacy as generated
import b1_current_build as build
import b1_priceview as view
from b1_coverage import key, need, read
from b1_current_build import digest, same
from b1_morelegacy import base, reservation, ROOT

SELF = "verification/deterministic/b1_legacyprice.py"
SCHEMA = "theseus.b1-legacy-price/1"
PLANS = {"measurement-legacy":view.LEGACY,"measurement-framework":view.PLAN}
NAMES = [*PLANS,"effort","stress"]
KEYS = ["legacy/"+n for n in NAMES]
TREE = "7716ae9739a6b70f55f986ab6747018e0e2a593e"
TAGS = {"effort":"cost","stress":"paired",**dict.fromkeys(PLANS,"runs")}


def recipe(root,name):
    need(name in NAMES,"unsupported stage")
    out = base(root,name)
    env = public.steps(root,"ordinary")[0]["env"]
    launch = root/"legacy-inputs/launch"
    steps = []
    def cmd(*argv):
        i = len(steps)
        settings = dict(env,TMPDIR=str(out/"tmp"),EPHYRA_REGRESSIONS_DIR=str(out/f"regressions-{i}"))
        steps.append(dict(argv=[*public.PY,*map(str,argv)],env=settings,cwd=str(ROOT),log=f"{i:03d}.log"))
    if name=="stress":
        for action in ("--run","--check"):
            cmd(view.STRESS,action,out/"paired")
    else:
        env.update(THESEUS_BASELINE=str(launch))
        if name in PLANS:
            legacy = name=="measurement-legacy"
            env.update(THESEUS_PROJECT=str(launch if legacy else ROOT))
            if legacy:
                env.update(THESEUS=str(base(root,"launch-build")/"theseus"))
            for action in ("run","report"):
                cmd(view.METER,action,PLANS[name],out/"runs")
        else:
            cost = out/"cost"
            original = ["--baseline-source",launch]
            cmd(view.COST,view.PLAN,cost,*original)
            cmd(view.CALIBRATE,"--calibrate",cost)
            cmd(view.METER,"effort",*original)
            for label in ("spans","replacement"):
                cmd(view.METER,"effort",*original,"--replacement",cost/(label+".json"))
            cmd(view.SHARED,cost)
    return steps


def bind(root,src,name):
    first = recipe(root,name)[0]
    return dict(**reservation(src,name),output=base(root,name).name,argv=first["argv"],env=first["env"])


def sources(root,src):
    need(root.is_absolute() and root.resolve()==root and not root.is_relative_to(ROOT) and
         not set(":\r\n\\").intersection(str(root)) and Path.cwd()==ROOT,"external workspace")
    readers = (view,view.panel,public,generated,build)
    need(Path(__file__).resolve()==ROOT/SELF and
         all(Path(m.__file__).resolve()==ROOT/m.SELF for m in readers),"shadowed reader")
    pins = {**public.RECIPES,**view.PIN}
    for f in (SELF,*(m.SELF for m in readers),generated.READER,"lean-toolchain","lake-manifest.json",
              *pins,"examples/library/queue.hpp",view.INV,*PLANS.values(),view.POLICY):
        sha = digest(ROOT/f)
        same(sha,src["files"][f]["sha256"],"reviewed source "+f)
        if f in pins:
            same(sha,pins[f],"pinned recipe "+f)


def jobs(root,src,reserved):
    sources(root,src)
    for name in ["current-build","launch-build",*NAMES]:
        same(reserved["legacy/"+name],reservation(src,name),"legacy stage "+name)
    return [bind(root,src,name) for name in NAMES]


def stamp(item,src,review,lo):
    need(type(item) is dict and item["status"]=="checked-observations" and
         item["acceptance"] is False and re.fullmatch(r"[0-9a-f]{64}",item["observation"]) and
         type(item["endNs"]) is int and 0<item["endNs"]<=lo,"prerequisite barrier")
    same([item[k] for k in ("revision","tree","review")],[src["commit"],src["tree"],review],"run identity")


def prerequisite(root,src,review,lo,name,current,launch):
    """Both inputs are supervisor verdicts from this B1 run. Never take them from job data."""
    need(type(lo) is int and lo>0 and re.fullmatch(r"[a-f0-9]{64}",review),"review")
    stamp(current,src,review,lo)
    same(current["schema"],build.SCHEMA,"build reader")
    same(current["command"],key(build.bind(root,src,build.reservation(src))),"current build identity")
    now = build.artifacts(root/build.OUTPUT,src)
    same(now,{k:current[k] for k in now},"current artifacts")
    if name=="stress":
        need(launch is None,"stress requires only B1")
        return
    stamp(launch,src,review,current["endNs"])
    project = root/"legacy-inputs/launch"
    same([launch[k] for k in ("key","canonical","canonicalTree","project")],
         ["legacy/launch-build",public.c.policies()[0]["canonical"],TREE,str(project)],"canonical inputs")
    same(key(view.panel.source_map(project)),launch["sources"],"canonical source archive")
    if name=="measurement-legacy":
        same(digest(project/build.CLI),launch["cli"],"canonical build")
        same(digest(base(root,"launch-build")/"theseus"),launch["cli"],"canonical CLI")
        same(key(build.objects(project/view.panel.LIB)),launch["objects"],"canonical objects")
    if name=="effort":
        for f in (view.PILOT,view.BEFORE):
            same(digest(ROOT/f),src["files"][f]["sha256"],"retained reference")


def dispatch(root,src,job,review,current,launch,lo):
    sources(root,src)
    name = job["output"].removeprefix("legacy-")
    same(job,bind(root,src,name),"reservation")
    prerequisite(root,src,review,lo,name,current,launch)
    return recipe(root,name)


def inventory(out,name,steps):
    need(out.is_dir() and out.resolve(strict=True)==out,"stage directory")
    dirs = {"tmp",TAGS[name],*(f"regressions-{i}" for i in range(len(steps)))}
    files = {"commands.json",*(s["log"] for s in steps)}
    same(sorted(p.name for p in out.iterdir() if p.name!="receipt.json"),sorted(dirs|files),"stage roots")
    hashes = {}
    for file in out.rglob("*"):
        rel = file.relative_to(out)
        if rel.parts==("receipt.json",):
            continue
        if file.is_symlink():
            need(name in PLANS and len(rel.parts)>=3 and rel.parts[0]=="runs" and
                 re.fullmatch(r"0(?:[01]\d|2[0-6])-0-(?:fresh|repeat)",rel.parts[1]),"indirect product")
            target = Path(steps[0]["env"]["THESEUS_PROJECT"])/view.panel.LIB/Path(*rel.parts[2:])
            need(file.readlink()==target and target.resolve(strict=True)==target,"overlay origin")
            value = ["ambient",str(target)]
        elif file.is_dir():
            value = None
        else:
            need(file.is_file() and file.stat().st_nlink==1,"indirect output")
            value = digest(file)
        hashes[str(rel)] = value
    need(all(hashes[f] is None for f in dirs) and all(type(hashes[f]) is str for f in files),"stage layout")
    return hashes


def supervisor(root,src,job,review,current,launch,lo,hi):
    steps = dispatch(root,src,job,review,current,launch,lo)
    name = job["output"].removeprefix("legacy-")
    out = base(root,name)
    hashes = inventory(out,name,steps)
    records = read(out/"commands.json",hashes["commands.json"])
    costs = public.commands(steps,records,hashes,lo,hi)
    need(all(r["peakKiB"]>0 for r in records),"empty command peak")
    logs = public.read_logs(out,steps,hashes)
    env = job["env"]
    if name=="stress":
        result = view.stress(out,env,src["commit"],logs,records[0])
    elif name in PLANS:
        result = view.comparison(out,env,PLANS[name],logs,records[0])
    else:
        result = view.effort(out,env,logs)
    return dict(schema=SCHEMA,command=key(job),stage=name,review=review,revision=src["commit"],tree=src["tree"],
                startNs=lo,endNs=hi,exit=0,cwd=str(ROOT),build=current["observation"],commands=hashes["commands.json"],
                canonical=None if launch is None else launch["observation"],artifacts=key(hashes),costs=costs,result=result)


def check(root,src,job,review,before,current,launch):
    same(job,bind(root,src,job["output"].removeprefix("legacy-")),"approved descriptor")
    path = root/job["output"]/"receipt.json"
    need(path.stat().st_nlink==1,"receipt alias")
    receipt = read(path,before["sha256"])
    lo,hi = before["startNs"],before["endNs"]
    same(before,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(path)),"supervisor stamp")
    same(receipt,supervisor(root,src,job,review,current,launch,lo,hi),"stage evidence")
    same(digest(path),before["sha256"],"receipt drift")
    return dict(**receipt,status="checked-observations",acceptance=False,observation=before["sha256"])
