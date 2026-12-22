"""Four preparation jobs. Never promote their nested recipes to delivery observations."""
from pathlib import Path
import json
import os
import re
import sys
import time

import b1_consumers as controller
import b1_coverage as cov
import b1_packages as pkg
import b1_sdk as sdk
import b1_stamp as stamp
from b1_packages import key, need, same, w, c, digest

SELF = w.BASE/"b1_prep.py"
SCHEMA = "theseus.b1-tutorial-preparation/1"
ROW = "tutorial-preparation"
POLICY = "4591ce4bf024e30cdff2c61f20ba2a2cd7085a59744c9f362d757e3a6e2d1a1b"
CASES = {"install-a":"ClientStepA","install-b":"ClientTransferB",
         "install-ba":"ClientBA","install-ab":"ClientAB"}
AB = "install-ab"
ROLES = dict(provider="provider",client="public",link="link",adequacy="result",witness="witness")
CONTROLS = ["link:missing-input","audit:producer-path","proof:bad-invariant"]


def series(matrix, name):
    row, = [v for v in matrix["rows"] if v["id"]==name]
    return cov.slots(dict(matrix,rows=[row]),[])


def roster(matrix):
    out = {}
    for s in series(matrix,ROW):
        same([s[f] for f in ("policy","cohort","arm","trial","protocol","output","lane","condition",
                             "input","replay","controls")],
             [POLICY,"tutorial","offline",1,"ordered","first","serial",None,"contract-only",
              list(ROLES),CONTROLS],"preparation protocol")
        out["slot/"+s["slot"]] = s
    same([s["case"] for s in out.values()],list(CASES),"preparation series")
    return out


def sources(slots):
    """Target files, reviewed recipes and closed set used by the AB edit controller."""
    same(slots,list(roster(cov.policies()[1]).values()),"tutorial source order")
    files={*c.PINS,SELF,w.SELF,controller.SELF,sdk.SELF,sdk.OBSERVER,pkg.SELF,stamp.SELF,
           w.CONTROLS,w.SOURCE,w.BASE/"b1_coverage.py",w.BASE/"b1_order.py",*stamp.originals(True)}
    for name in c.GROUPS["Both"]:
        files.update(c.sources(c.recipe(name)))
        files.add(w.BASE/"packages"/(name+".json"))
    for directory,suffixes in ((w.EDIT,{".lean",".patch",".sh"}),(w.AUDIT,{".py"}),
                               (Path("tests/framework/edited"),{".lean"}),
                               (Path("tests/framework/derived"),{".lean"})):
        files.update(p.relative_to(w.ROOT) for p in (w.ROOT/directory).iterdir() if p.suffix in suffixes)
    return sorted(set(map(str,files)))


def package(folder,src,case,matrix):
    # Use only the first source-kit recipe, with a *different absolute*
    # work root in its command hash. No package reservation is discharged.
    template, = [s for s in series(matrix,"packages")
                  if s["case"]==case and s["arm"]=="source-package" and s["trial"]==1 and s["output"]=="first"]
    return template,pkg.bind(folder,src,template)


def descriptor(root,src,slot,matrix):
    output="prepare-"+slot["slot"]
    _,child=package(root/output,src,slot["case"],matrix)
    obligation=dict(policy=key(slot),lane="serial",revision=src["commit"])
    return dict(keys=["slot/"+slot["slot"]],lane="serial",revision=src["commit"],condition=None,
                policy=key([obligation]),output=output,argv=child["argv"],env=child["env"])


def project(root,src,slots,routes=None):
    matrix=cov.policies()[1]
    issued=roster(matrix)
    for module,path in ((sys.modules[__name__],SELF),(controller,controller.SELF),(stamp,stamp.SELF)):
        same(str(Path(module.__file__).resolve()),str(w.ROOT/path),"local reader")
    for f in sources(list(issued.values())):
        same(digest(w.ROOT/f),src["files"][f]["sha256"],"tutorial input "+f)
    stamp.material(True)
    return proposals(root,src,slots,routes,matrix)


def proposals(root,src,slots,routes,matrix):
    issued=roster(matrix)
    actual={k:s for k,s in slots.items() if s["row"]==ROW}
    same(list(actual.items()),list(issued.items()),"tutorial slot order")
    jobs,last={},0
    for k,s in issued.items():
        j=descriptor(root,src,s,matrix)
        if routes is not None:
            r=routes[k]
            same([r[f] for f in ("command","output","ordinal")],[key(j),j["output"],0],"preparation job")
            need(type(r["wave"]) is int and last<r["wave"],"preparation order")
            last=r["wave"]
        jobs[k]=j
    return jobs,{}


def basis():
    """The supervisor pins this provisional tool set independently before any preparation."""
    prefix=c.canonical(c.default_prefix())
    tools=[*(prefix/"bin"/m for m in ("lake","lean","leanchecker")),w.ROOT/sdk.CLI,
           Path(sys.executable),*(Path("/usr/bin")/m for m in ("g++","clang++-22","bash","patch","sha256sum"))]
    return dict(sdk=sdk.tree(sdk.sdk_files(sdk.SOURCE)),
                tools={str(p):digest(p.resolve(strict=True)) for p in tools})


def ready(root,src,slot,job,review,tool_pin):
    need(re.fullmatch("[0-9a-f]{64}",review),"review digest")
    matrix=cov.policies()[1]
    rows=roster(matrix)
    name="slot/"+slot["slot"]
    same(slot,rows[name],"tutorial reservation")
    same(job,project(root,src,rows)[0][name],"reviewed preparation")
    trusted=basis()
    same(key(trusted),tool_pin,"provisional support")
    folder=root/job["output"]
    return folder,trusted,package(folder,src,slot["case"],matrix)


def consumer_path(folder, search):
    roots=[str(p) for p in sdk.roots(folder/sdk.SOURCE,c.canonical(c.default_prefix()))]
    entries=search.split(os.pathsep)
    for value in entries:
        need(value and Path(value).is_absolute() and not Path(value).resolve().is_relative_to(w.ROOT),
             "producer or relative search path")
    same(entries,roots,"restricted source SDK roots")


def rejected(f, reason):
    try:
        f()
    except ValueError as ex:
        same(str(ex),reason,"negative diagnosis")
        return reason
    raise ValueError("control accepted "+reason)


def controls(folder,case,files,search):
    # Replay the two bad-input checks in the reader itself. No altered files or jobs.
    target=pkg.ORDER[case][-1]
    unit,=[t for t in c.recipe(target)["translations"] if t["mod"]==CASES[case]]
    c.quoted(files,unit)
    absent=unit["headers"][0]
    short={k:v for k,v in files.items() if k!=absent}
    reason="missing include in "+unit["client"]
    one=rejected(lambda:c.quoted(short,unit),reason)
    consumer_path(folder,search)
    two=rejected(lambda:consumer_path(folder,search+os.pathsep+str(w.ROOT/".lake/build/lib/lean")),
                 "producer or relative search path")
    return {CONTROLS[0]:dict(removed=absent,rejection=one),CONTROLS[1]:two}


def side_steps(folder,full):
    for name,cwd,env,argv in stamp.steps(folder/"stamp",full):
        yield dict(name=name,cwd=str(cwd),env=env,argv=argv,producer=False)
    if full:
        yield dict(name="edit",cwd=str(w.ROOT),env=w.environment(),
                   argv=[sys.executable,"-IB",str(w.SELF),"run",str(folder/"edit/trial")],producer=True)


def streams(folder,name):
    log=folder/"edit" if name=="edit" else folder/"stamp/log"/name
    return log/"stdout",log/"stderr"


def artifact(folder,name):
    if name=="edit":
        return w.snapshot(folder/"edit/trial")
    if name=="replay":
        return None
    if name.startswith(("write-","check-")):
        return digest(folder/"stamp"/(name.partition("-")[2]+".lean"))
    return digest(folder/"stamp"/(name+".olean"))


def event(folder,step,start,end):
    out,err=streams(folder,step["name"])
    need(step["name"]=="edit" or not c.regular(err).stat().st_size,"tutorial diagnostic")
    return dict(**step,startNs=start,endNs=end,exit=0,stdout=digest(out),stderr=digest(err),
                artifact=artifact(folder,step["name"]))


def workflow(folder,src,trusted,row,complete):
    """Use all public development readers. Never present the rehearsal as a delivery pair."""
    base=folder/"edit"
    same(sorted(p.name for p in c.canonical(base).iterdir()),["stderr","stdout","trial"],"edit outputs")
    trial=base/"trial"
    plan=w.context(trial)
    same([plan["revision"],plan["tree"],plan["tools"]],[src["commit"],src["tree"],trusted["tools"]],
         "edit revision and tools")
    for path,pin in plan["inputs"].items():
        same(src["files"][path]["sha256"],pin,"edit input "+path)
    verdict=w.verify(trial,plan,complete=True) if complete else w.read(trial/"index.json")
    same(w.read(trial/"index.json"),verdict,"edit verdict")
    same([verdict["acceptance"],verdict["newBodyCredits"],verdict["scope"]],
         [False,0,"public-development"],"edit scope")
    names=[s["name"] for s in plan["steps"]]
    same([s["name"] for s in verdict["stages"]],names,"edit order")
    same((base/"stdout").read_text(),json.dumps(verdict,sort_keys=True,indent=2)+"\n","edit stdout")
    same((base/"stderr").read_text(),"".join("Starting "+n+"\n" for n in names),"edit stderr")
    last=row["startNs"]
    for s in verdict["stages"]:
        raw=w.read(trial/"log"/s["name"]/"result.json")
        need(last<=raw["startNs"]<raw["endNs"]<=row["endNs"],"edit stage outside rehearsal")
        last=raw["endNs"]
    same(w.context(trial),plan,"edit context during review")
    return dict(stages=verdict["stages"],comparison=verdict["comparison"],manifest=verdict["manifest"])



def times(lo,hi,*intervals):
    need(type(lo) is type(hi) is int and 0<lo<hi,"tutorial wall clock")
    spans={}
    last=lo
    for name,start,end in intervals:
        need(name not in spans and type(start) is type(end) is int and last<=start<end<=hi,
             "duplicate, overlapping or invalid interval "+name)
        spans[name]=end-start
        last=end
    return dict(stepsNs=spans,wallNs=hi-lo,unassignedNs=hi-lo-sum(spans.values()))


def observe(folder,src,slot,job,review,trusted,inner,raw,complete):
    case=slot["case"]
    full=case==AB
    recipe,nested=inner
    pkg_dir=folder/nested["output"]
    names=[sdk.SOURCE,nested["output"],"stamp"]+(["edit"] if full else [])
    if complete:
        names.append("receipt.json")
    same(sorted(f.name for f in c.canonical(folder).iterdir()),sorted(names),"preparation inventory")
    start,end=raw["startNs"],raw["endNs"]
    setup=raw["sdkEndNs"]
    before=raw["source"]
    commands=raw["events"]
    plan=list(side_steps(folder,full))
    same([e["name"] for e in commands],[p["name"] for p in plan],"tutorial sequence")
    charge=times(start,end,("source-sdk",start,setup),
                 ("installation",before["startNs"],before["endNs"]),
                 *((r["name"],r["startNs"],r["endNs"]) for r in commands))
    same(sdk.check_sdk(folder,sdk.SOURCE),trusted["sdk"],"source SDK")
    reading=pkg.check_source(folder,src,recipe,nested,review,before)
    same([reading["case"],reading["installationOrder"],reading["ordinaryCredits"]],
         [case,pkg.ORDER[case],0],"installation case")
    ready_control={}
    for step,row in zip(plan,commands,strict=True):
        same(row,event(folder,step,row["startNs"],row["endNs"]),"retained step "+step["name"])
        ready_control[step["name"]]=row
    tutorial=stamp.validate(folder/"stamp",full,ready_control)
    plans,files,_=c.installed(pkg_dir/"project",reading["target"],c.expectations(reading["target"]))
    roles={name:[m for plan in plans for r,m,_ in c.units(plan) if r==role]
           for name,role in ROLES.items()}
    need(all(roles.values()),"empty tutorial role")
    failed=controls(folder,case,files,job["env"]["LEAN_PATH"])
    failed[CONTROLS[2]]=tutorial["verifiedModel"]
    same(list(failed),slot["controls"],"tutorial controls")
    edit=workflow(folder,src,trusted,ready_control["edit"],complete) if full else None
    # The child template's key belongs exclusively to its private directory.
    # Only the outer tutorial key may appear in a supervisor observation.
    report={k:reading[k] for k in ("target","installationOrder","includeOrders","normal","claims","children",
        "moduleAcknowledgements","elapsedNs","childMs","ownerMs","roleMs","duplicateChecks")}
    return dict(schema=SCHEMA,scope="public-preparation",revision=src["commit"],command=key(job),
                review=review,slot=slot,provisional=key(trusted),startNs=start,endNs=end,
                sdkEndNs=setup,source=before,events=commands,times=charge,roles=roles,controls=failed,
                manifests={n:digest(pkg_dir/"bundles"/n/"bundle.json") for n in pkg.ORDER[case]},
                sourceTree=w.snapshot(pkg_dir),installation=report,invariant=tutorial,edit=edit,
                transferSealsChecked=False,acceptance=False,newBodyCredits=0)


def produce(root,src,slot,job,review,tool_pin,invoke,clock=time.monotonic_ns):
    """Supervisor-only callback invoke(step, stdout, stderr). Keep all failed attempts."""
    folder,trusted,inner=ready(root,src,slot,job,review,tool_pin)
    full=slot["case"]==AB
    events=[]
    start=clock()
    folder.mkdir(mode=0o700)
    pending="source-sdk"
    try:
        pin=sdk.stage_sdk(folder,sdk.SOURCE)
        same(pin,trusted["sdk"],"reviewed source SDK")
        setup=clock()
        pending="installation"
        before=controller.produce(folder,src,*inner,review,pin,invoke,clock)
        pending="stamp"
        for path,data in stamp.material(full).items():
            destination=folder/"stamp"/path
            destination.parent.mkdir(parents=True,exist_ok=True)
            with destination.open("xb") as f:
                f.write(data)
        for step in side_steps(folder,full):
            pending=step["name"]
            out,err=streams(folder,pending)
            out.parent.mkdir(parents=True)
            lo=clock()
            with out.open("xb") as stdout,err.open("xb") as stderr:
                status=invoke(step,stdout,stderr)
            hi=clock()
            same(status,0,"tutorial child "+pending)
            events.append(event(folder,step,lo,hi))
        end=clock()
        pending="observe"
        raw=dict(startNs=start,endNs=end,sdkEndNs=setup,source=before,events=events)
        data=observe(folder,src,slot,job,review,trusted,inner,raw,False)
        same(basis(),trusted,"support during preparation")
        w.write(folder/"receipt.json",data)
    except BaseException as ex:
        w.write(folder/"failed.json",dict(command=key(job),startNs=start,endNs=clock(),pending=pending,
                                          error=type(ex).__name__,events=events))
        raise
    return dict(command=key(job),startNs=start,endNs=end,exit=0,sha256=digest(folder/"receipt.json"))


def check(root,src,slot,job,review,tool_pin,before):
    """Reconstruct receipt on a sealed submission, including the local AB data readers."""
    folder,trusted,inner=ready(root,src,slot,job,review,tool_pin)
    seal=w.snapshot(folder)
    path=folder/"receipt.json"
    raw=cov.read(path,before["sha256"])
    same(before,dict(command=key(job),startNs=raw["startNs"],endNs=raw["endNs"],exit=0,
                     sha256=digest(path)),"preparation receipt")
    same(raw,observe(folder,src,slot,job,review,trusted,inner,raw,True),"preparation report")
    same(ready(root,src,slot,job,review,tool_pin)[1],trusted,"support during review")
    same(w.snapshot(folder),seal,"preparation changed during review")
    return dict(status="checked-preparation",observation=before["sha256"],**raw)
