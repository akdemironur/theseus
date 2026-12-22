"""Reconstruct the plain Lake package arm from reviewed sources and authenticated records.
No trial command is evaluated. The caller authenticates B1 coverage and the supervisor.
"""
import json
import os
from pathlib import Path
import re
import sys

BASE = Path("verification/deterministic")
SELF = BASE / "b1_plain.py"
GEN = BASE / "plain_lake.py"
SCHEMA = "theseus.b1-plain-lake/1"
sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_packages as pkg
from b1_packages import c, coverage, digest, key, need, same, w, ORDER
from b1_sdk import CLI, LIBS, PLAIN, check_sdk, readers, roots, sdk_files, stage_sdk, support_modules, tree


def expected(src,case):
    """Independently derive the kit, source partitions and expected command ownership."""
    target = ORDER[case][-1]
    pkg.local_sources(src,target)
    for path in [SELF,GEN]:
        same(digest(w.ROOT/path),src["files"][str(path)]["sha256"],"plain adapter source")
    bundles = c.expectations(target)
    plans,parts = [],{}
    for name in c.GROUPS[target]:
        bundle = bundles[name]
        plans.append(bundle["plan"])
        parts[name] = dict(bundle["files"])
        for path,pin in bundle["pins"]+bundle["files"]:
            same(src["files"][path]["sha256"],pin,"B1 input "+path)
        mod,pin = pkg.RESULTS[name]
        same(parts[name]["tests/framework/clients/"+mod+".lean"],pin,"result source")
    common = {"lean-toolchain":digest(w.ROOT/"lean-toolchain"),
        "lakefile.toml":coverage.digest(b'name = "consumer"\n'),
        "lake-manifest.json":coverage.digest(b'{"version":"1.3.0","packagesDir":".lake/packages",'
            b'"packages":[],"name":"consumer","lakeDir":".lake","fixedToolchain":false}\n')}
    for mod in c.TOOLS:
        file = mod.replace(".","/")+".lean"
        common[file] = digest(w.ROOT/file)
    parts["common"] = common
    modules = [n for p in plans for n in c.module_list(p)]
    parts["audit"] = {"PackageAudit.lean":coverage.digest(c.audit_source(plans,modules).encode()),
        "inputs.json":coverage.digest(c.encoded([bundles[n] for n in c.GROUPS[target]])+b"\n")}
    files = {n+"/"+k:v for n,group in parts.items() for k,v in group.items()}
    files["plain_lake.py"] = digest(w.ROOT/GEN)
    for f in ("check.py","Occurrences.lean"):
        files[str(w.AUDIT/f)] = digest(w.ROOT/w.AUDIT/f)
    item = dict(schema="theseus.plain-lake/1",case=case,order=ORDER[case],coverage=pkg.shape(plans),
                files=files,contents=parts)
    return item,bundles


def setup(item):
    """Expected command acknowledgements and source-only snapshots at both boundaries."""
    names = item["order"]
    pin = coverage.digest(c.encoded(item)+b"\n")
    stages = {"prepare":(pin,tree({**item["files"],"kit.json":pin}))}
    first = ["common",*(n for n in names if n!="Both")]
    phases = [("first",first),("add",["Both","audit"])] if "Both" in names else [("first",first+["audit"])]
    inventory = {}
    for name,labels in phases:
        for label in labels:
            addition = item["contents"][label]
            need(not inventory.keys() & addition.keys(),"overlapping installed paths")
            inventory.update(addition)
        stages[name] = (json.dumps(labels),tree(inventory))
    return stages


def steps(folder,item):
    kit,build,sdk = folder/"kit",folder/"build",folder.parent/PLAIN
    prefix = c.canonical(c.default_prefix())
    run = [sys.executable,"-IB",str(kit/"plain_lake.py")]
    pin = setup(item)["prepare"][0]
    args = [pin,str(build)]
    env = w.environment()
    worker = dict(env,LEAN_PATH=os.pathsep.join(map(str,roots(sdk,prefix))))
    yield "prepare",w.ROOT,env,[sys.executable,"-IB",str(GEN),"prepare",item["case"],str(kit)]
    for name in list(setup(item))[1:]:
        yield name,folder,env,[*run,name,*args]
    yield "verify",build,env,["lake","env",*run,"verify",*args,str(sdk),str(prefix)]
    yield "occurrences",build,worker,["lean","-j1","--run",str(kit/w.AUDIT/"Occurrences.lean"),str(build)]


def approved_slot(slot):
    need(slot["row"]=="packages" and slot["arm"]=="plain-lake" and slot["case"] in ORDER,
         "expected plain Lake slot")
    matrix = coverage.policies()[1]
    row, = [r for r in matrix["rows"] if r["id"]=="packages"]
    same([s for s in coverage.slots(dict(matrix,rows=[row]),["packages"])
          if s["slot"]==slot["slot"]],[slot],"package slot")


def bind(root,src,slot,fresh=False):
    approved_slot(slot)
    need(root.is_absolute() and root.resolve()==root and not root.is_relative_to(w.ROOT)
         and not set(":\n\r\\").intersection(str(root)), "external root")
    item,_ = expected(src,slot["case"])
    label = "plain-"+slot["case"]+"-"+slot["slot"]
    folder = root/label
    need(not fresh or not os.path.lexists(folder),"existing trial")
    argv, = [args for n,_,_,args in steps(folder,item) if n=="verify"]
    attr = dict(policy=key(slot),lane="serial",revision=src["commit"])
    return dict(keys=["slot/"+slot["slot"]],revision=src["commit"],lane="serial",condition=None,
                policy=key([attr]),output=label,env=w.environment(),argv=argv)


def supervisor(folder,item,job,review,lo,hi,records,sdk_pin):
    """Stage snapshots must be taken by the supervisor, including first before add."""
    need(re.fullmatch("[0-9a-f]{64}",review) and type(lo) is type(hi) is int and 0<lo<hi,
         "outer interval")
    early = setup(item)
    c.exact(folder/"setup",[n+"/"+s for n in early for s in ("stdout","stderr")])
    same(w.snapshot(folder/"kit"),early["prepare"][1],"kit bytes")
    sealed = w.snapshot(folder/"build")
    previous = lo
    for (name,cwd,env,argv),row in zip(steps(folder,item),records,strict=True):
        a,b = row["startNs"],row["endNs"]
        need(type(a) is type(b) is int and previous<=a<b<=hi,"stage clock "+name)
        previous = b
        out,err = pkg.streams(folder,name)
        stamp = early[name][1] if name in early else sealed
        same(row,dict(name=name,argv=argv,cwd=str(cwd),env=env,startNs=a,endNs=b,exit=0,
                      stdout=digest(out),stderr=digest(err),snapshot=stamp),"stage "+name)
        need(out.stat().st_nlink==err.stat().st_nlink==1 and not err.stat().st_size,
             "streams "+name)
        if name in early:
            need(out.read_bytes()==(early[name][0]+"\n").encode(),"setup acknowledgement")
        if name=="verify":
            want = dict(case=item["case"],coverage=item["coverage"],acceptance=False,ordinaryCredits=0)
            need(out.read_bytes()==(json.dumps(want,sort_keys=True)+"\n").encode(),"verifier coverage")
    return dict(schema=SCHEMA,review=review,command=key(job),target=item["order"][-1],sdk=sdk_pin,
                startNs=lo,endNs=hi,exit=0,steps=records)


def results(folder,item,bundles,records):
    target = item["order"][-1]
    profile = item["coverage"]
    build = folder/"build"
    audit,occ = readers(folder.parent/PLAIN)
    plans = [bundles[n]["plan"] for n in c.GROUPS[target]]
    files = {p:w.ROOT/p for b in bundles.values() for p,_ in b["files"]}
    for group in item["contents"].values():
        for p,pin in group.items():
            same(digest(build/p),pin,"installed bytes "+p)
    report = audit.check_output(build,c.default_prefix(),plans,files,c.declarations(files,plans),
                                bundles,False)
    count,replayed,size = w.SIZES[target]
    same(report["coverage"],dict(compiled=replayed,replayAcknowledgements=replayed,
         individuallyFresh=False,newBodyCredits=0,measuredClaims=count),"measured coverage")
    same(report["replay"],profile["replay"],"named replay")
    verify = records["verify"]
    elapsed = w.nested(build/"logs","verify-"+target,profile["jobs"],verify["startNs"],verify["endNs"])
    owners = pkg.prices(profile,report,elapsed)
    raw = coverage.read(folder/"occurrences.json",records["occurrences"]["stdout"])
    obs = occ.verify(raw,occ.reference(target,build))
    same([obs["schema"],obs["target"],obs["output"],obs["moduleAcknowledgements"],obs["ordinaryCredits"]],
        ["theseus.package.occurrence-audit/1",target,str(build),replayed,0],"observation identity")
    same([m["module"] for m in obs["modules"]],profile["replay"],"module occurrences")
    same(sorted(obs["claims"]),sorted(profile["claims"]),"theorem occurrences")
    orders, normal = pkg.judgments(plans, item["case"], obs)
    return dict(target=target,installationOrder=item["order"],includeOrders=orders,
                normal=normal,claims=obs["claims"],
                children=size,childMs=elapsed,ownerMs=owners,roleMs=report["totalChildMs"],
                moduleAcknowledgements=replayed,duplicateChecks=obs["duplicateChecks"],
                individuallyFresh=False,ordinaryCredits=0)


def check_plain(root,src,slot,job,review_pin,before):
    same(job,bind(root,src,slot),"reviewed plain job")
    folder = root/job["output"]
    item,bundles = expected(src,slot["case"])
    sdk_pin = check_sdk(root, PLAIN)
    same(sorted(f.name for f in c.canonical(folder).iterdir()),
         sorted("setup kit build stdout stderr occurrences.json occurrences.stderr receipt.json".split()),
         "outer inventory")
    path = folder/"receipt.json"
    raw = coverage.read(path,before["sha256"])
    lo,hi = before["startNs"],before["endNs"]
    same(before,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(path)),"predecessor")
    need(path.stat().st_nlink==1,"aliased receipt")
    same(raw,supervisor(folder,item,job,review_pin,lo,hi,raw["steps"],sdk_pin),"supervisor")
    rows = {r["name"]:r for r in raw["steps"]}
    answer = results(folder,item,bundles,rows)
    same(digest(path),before["sha256"],"receipt changed during review")
    return dict(schema=SCHEMA,status="checked-observations",acceptance=False,newBodyCredits=0,
                revision=src["commit"],review=review_pin,command=key(job),observation=before["sha256"],
                case=slot["case"],key=job["keys"][0],
                elapsedNs={n:r["endNs"]-r["startNs"] for n,r in rows.items()},**answer)
