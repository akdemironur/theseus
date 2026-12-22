"""Public invalidation command projection. Trusted input comes from b1_changes.plan.

No worker configuration or proof script comes from a stored observation.
"""
from dataclasses import dataclass
from pathlib import Path
import json
import re
import sys

import b1_apps as apps
# Import the policy and source generators before checking module locations.
import b1_current
import b1_negative
import b1_coverage
import b1_changes as c
import b1_enclosing as e
import b1_invalidations as a
from b1_changes import key, same, need

BASE = apps.V
ROOT = apps.ROOT
PROBE = BASE/"invoke-audit/Probe.lean"
TEST = Path("tests/framework")
NATIVE = ("A","B","AB","BA","EditA","EditB")
ENGINE = "icontrol itrace isupport icharge edit_support changes versions current negative count reset wide idle enclosing invalidations apps coverage order".split()
GROUPS = {
    "":"AccumulatorPublic Accumulator OwnerDestroy Shift",
    "algorithms":"CountSelection CountRuns CountPaths",
    "edits":"Compare Reset Replace ReuseReset BindingRead Observers",
    "maintenance":"GetterPlan MaintenanceClient ResetPrefix " + " ".join(e.wide.common_reports()) +
                  " " + " ".join(e.idle.COMMON),
}
SUPPORT = {name:TEST/group/(name+".lean") for group,names in GROUPS.items() for name in names.split()}
SUPPORT.update({"tests.framework."+n:TEST/(n.replace(".","/")+".lean")
                for n in ("AuditModules","KernelDeps","diagnostics.Site","diagnostics.Probe")})
TOOLS = dict(importer=str(apps.CLI),lean=str(apps.LEAN),checker=str(apps.KERNEL))
TRACE = "IParentTrace"
HEAD = "import Theseus.Declarations\n"
VERSION = "theseus.b1-invalidation-role/1"


def sources():
    return sorted(set(map(str,[*SUPPORT.values(),*c.versions.HEADERS,e.WIDE_USE,
        "lean-toolchain",PROBE,apps.INSPECT,"lake-manifest.json","lakefile.toml",BASE/"matrix/plan.json",
        BASE/"pair/edits.py",BASE/"pair/generate.py",*(BASE/("b1_"+s+".py") for s in ENGINE)])))


def validate_location(src):
    need(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd()==ROOT,"python3 -IB from source root")
    for name in ENGINE:
        name = "b1_"+name
        if name in sys.modules:
            same(str(Path(sys.modules[name].__file__).resolve()),str(ROOT/BASE/(name+".py")),name+" shadow")
    for f in sources():
        apps.get(src,f)
    same(apps.get(src,"lean-toolchain").decode().strip(),apps.TOOL,"toolchain")


def observer(probe, modules):
    # Downstream projection. Keep the original declaration, edge and register output format.
    before = "let worker := (`tests.framework.invoke).isPrefixOf m || m == `RegistrationProbe"
    need(probe.count(before)==1 and modules and len(set(modules))==len(modules),"probe template")
    need(all(re.fullmatch("[A-Za-z][A-Za-z0-9_]*",m) for m in modules),"module name")
    rule = "let worker := [" + ",".join("`"+m for m in modules) + "].contains m"
    alias = '        emit "alias" [toJson m, toJson c.name, toJson resolved]'
    need(probe.count(alias)==1,"alias template")
    observe = """        let some (.thmInfo active) := env.checked.get.find? c.name
          | throwError "duplicate non-theorem {c.name}"
        let .thmInfo own := c
          | throwError "expected theorem in {m}"
        unless active.levelParams == own.levelParams && active.type.equal own.type do
          throwError "changed signature {c.name} in {m}"
        let deps := own.value.getUsedConstants.filter (project env)
        emit "copy" [toJson m, toJson c.name, toJson resolved, toJson (active.value.equal own.value),
          toJson deps]
        todo := c.name :: todo
        todo := deps.toList ++ todo"""
    start = "  let mut todo := []"
    stop = "  for (key, _) in (← labelExtensionMapRef.get).toList do"
    need(probe.count(start)==probe.count(stop)==1,"occurrence inventory")
    body = probe.replace(start,start+"\n  let mut copies := 0").replace(before,rule)
    body = body.replace(alias,observe+"\n        copies := copies + 1")
    body = body.replace(stop,'  emit "copies" [toJson copies]\n'+stop)
    return "".join("import "+m+"\n" for m in modules) + body


@dataclass
class Plan:
    root: Path
    src: dict
    bundle: tuple
    consumer: str
    probe: str
    runs: dict
    jobs: dict


def env(root,work,part):
    from b1_isupport import worker_env
    return worker_env(root,work,part)


def layer(name,order,sources,units,probe,copies=None):
    copies = copies or {}
    imports = {u["module"]:u for u in units}
    need(not imports.keys() & copies.keys(),"copied and generated import")
    same(sorted([m+".lean" for m in order]),sorted([*sources,*(m+".lean" for m in [*copies,*imports])]),
         "module coverage "+name)
    support=set()
    for i,m in enumerate(order):
        source=sources.get(m+".lean",HEAD)
        for dep in re.findall(r"^import (\S+)$",source,re.M):
            if dep not in order[:i]:
                need(dep in SUPPORT or dep.startswith("Theseus."),"unreviewed or later import "+dep)
                support.add(dep)
    code={**sources,TRACE+".lean":observer(probe,order)}
    return dict(name=name, order=[*order,TRACE], sources=code, units=imports, copies=copies,
                support=sorted(support))


def seed_layer(seed,probe):
    # Price a complete original policy and direct proof. No seed objects on the current path.
    order=seed["importOrder"]+["InvArmPolicy"]
    modules={m+".lean":seed["lean"][m+".lean"] for m in order[3:-1]}
    modules["InvArmPolicy.lean"]=a.registration(seed)
    return layer("seed",order,modules,seed["translations"],probe)


def parent_layer(current,probe):
    # Only the current job's checked .lean translations cross this boundary.
    # The comparison re-elaborates its own predecessor materials. No old executable import.
    name="comparison" if current["supplement"] else "parent"
    if current["currentModule"]=="InvPrevious":
        return layer(name,current["order"],current["sources"],[current["alias"]["unit"]],probe)
    copies={current["currentModule"]:"current"}
    if current["priorModules"]:
        same(current["priorModules"],["InvPrevious","InvPreviousReset"],"old parent names")
        copies["InvPrevious"]="current"
    return layer(name,current["order"],current["sources"],[],probe,copies)


def build(root,src,bundle,consumer,probe,routes=None):
    """Static builder from trusted data, also used by process-free tests."""
    files=bundle[1]["edit-a","independent"]["files"]
    joins=e.controller(bundle,consumer)
    jobs,runs={},{}
    for (row,work),ref in zip(a.directions(bundle),joins["directions"],strict=True):
        role=row["role"]
        k,s=role["key"],role["slot"]
        same([ref["key"],ref["getter"]],[k,row["program"]],"owner")
        case,h,edit=s["case"],s["history"],s["edit"]
        item=bundle[2][case,h,edit]
        seed=bundle[1][case,h]
        previous=role["predecessor"]
        before=runs[previous]["item"] if previous else seed
        same(before["input"],item["predecessor"],"effective predecessor")
        same(a.policy(before),row["expected"]["priorTable"],"prior policy")
        need(k not in jobs and role["reservation"]["revision"]==src["commit"],"owner revision")
        stack=[]
        if work["previous"] and not previous:
            stack.append(seed_layer(seed,probe))
        units=[*work["units"]]+([work["previous"]] if work["previous"] else [])
        stack.append(layer("current",work["compile"],work["sources"],units,probe))
        direct=e.material(files,item,consumer)
        same(ref["current"],e.descriptor(direct)["seal"],"current owner")
        extra=None
        # The comparison is diagnostic only. Neither filter is allowed to
        # smuggle this proof into a missed span or declaration.
        if ref["candidate"] and s["arm"]=="effect":
            extra=e.material(files,item,consumer,supplement=True)
            same(ref["candidate"]["seal"],e.descriptor(extra)["seal"],"comparison owner")
            if extra["priorModules"]:
                need(previous and work["previous"],"adjacent role lacks earlier import")
                old=runs[previous]["parent"]
                same(old["alias"]["kind"],e.MOVED,"previous capture")
                same(old["alias"]["unit"],work["previous"],"moved replay input")
                same(old["sources"]["InvPreviousReset.lean"],extra["sources"]["InvPreviousReset.lean"],
                     "moved capture source")
            stack.append(parent_layer(extra,probe))
        stack.append(parent_layer(direct,probe))
        folder=root/s["slot"]
        job=dict(role["reservation"],output=s["slot"],env=env(root,folder/"parent",stack[-1]),
                 argv=[TOOLS["checker"],"-v",*stack[-1]["order"]])
        if routes is not None:
            same([routes[k]["command"],routes[k]["output"]],[key(job),job["output"]],"actual route")
        jobs[k]=job
        runs[k]=dict(row=row,work=work,item=item,before=before,parent=direct,comparison=extra,
                     stack=stack,owner=key([ref,stack,job]))
    same(len(jobs),152,"ordered invalidation jobs")
    return jobs,Plan(root,src,bundle,consumer,probe,runs,jobs)


def project(root,src,slots,routes=None):
    need(root.is_absolute() and root.is_dir() and root.resolve(strict=True)==root and
         not root.is_relative_to(ROOT) and not re.search(r"[\s:\\{}]",str(root)),"output root")
    validate_location(src)
    files={f:apps.get(src,f).decode() for f in c.versions.HEADERS}
    matrix=json.loads(apps.get(src,BASE/"matrix/plan.json"))
    bundle=c.plan(src,matrix,slots,files,routes)
    return build(root,src,bundle,apps.get(src,e.WIDE_USE).decode(),apps.get(src,PROBE).decode(),routes)


def render(run):
    """Static files by relative output path. Native and built files are never cached inputs."""
    work=run["work"]
    sources={}
    def headers(group,files):
        sources[group+"/lean-toolchain"]=apps.TOOL+"\n"
        sources[group+"/lakefile.toml"]='name = "invalidationInput"\n'
        sources.update({group+"/"+n:text for n,text in files.items()})
    for part in run["stack"]:
        group=part["name"]
        if group=="current":
            headers(group,work["current"])
            if work["prior"]:
                headers("prior",work["prior"])
        elif group=="seed":
            headers(group,run["before"]["files"])
        elif part["units"]:
            headers(group,run["item"]["files"])
        sources.update({group+"/"+n:text for n,text in part["sources"].items()})
    return sources


def _part(folder,run,part):
    """Reproduce the adjacent recipe and insert only a downstream observer, closure and named replay."""
    group=part["name"]
    here=folder/group
    if group=="current":
        base=list(a.commands(run["row"],run["work"],folder,TOOLS))
        for cwd,name,argv in base[:-1]:
            yield cwd,name,argv
        same(base[-1],(str(here),"kernel",[TOOLS["checker"],"-v",*part["order"][:-1]]),"kernel prefix")
        compile_order=[TRACE]
    else:
        for name,u in part["units"].items():
            argv=[TOOLS["importer"],"import",u["source"],str(here/(name+".lean")),
                  "--name",u["program"],"--library","--declarations",
                  *(f for r in u["roots"] for f in ("--include",r))]
            yield str(here),"write-"+name,[*argv,"--write"]
            yield str(here),"read-"+name,argv
        compile_order=part["order"]
    for name in compile_order:
        yield str(here),name,[TOOLS["lean"],"-j1","-DElab.async=false","-R",str(here),
                             "-o",str(here/(name+".olean")),str(here/(name+".lean"))]
    yield str(here),"closure",[TOOLS["lean"],"-j1","--run",str(ROOT/apps.INSPECT),"--closure",TRACE]
    yield str(here),"kernel",[TOOLS["checker"],"-v",*part["order"]]


def specs(plan,k):
    run=plan.runs[k]
    job=plan.jobs[k]
    folder=plan.root/job["output"]
    for part in run["stack"]:
        group=part["name"]
        here=folder/group
        for cwd,tag,argv in _part(folder,run,part):
            name=group+"-"+tag
            cmd=[str(apps.CLOCK),"-f","%M","-o",str(folder/"logs"/(name+".rss")),*argv]
            artifact=None
            if tag.startswith(("write-","read-")):
                artifact=group+"/"+tag.split("-",1)[1]+".lean"
            elif tag in part["order"]:
                artifact=group+"/"+tag+".olean"
            yield dict(name=name,argv=cmd,env=env(plan.root,here,part),cwd=cwd,seconds=240,artifact=artifact)


def recipes(plan):
    for k in plan.jobs:
        yield k,render(plan.runs[k]),list(specs(plan,k))


def approved(release,snapshot,plan,review,pin,root):
    """Reconstruct the same 152 accepted command identities as the resolver."""
    import b1_coverage as cov
    need(Path(cov.__file__).resolve()==ROOT/BASE/"b1_coverage.py","unexpected coverage module")
    actual=dict(cov.check(release,snapshot,plan,review,pin)["final"])
    lock=cov.read(review,pin)
    src=cov.read(snapshot,lock["snapshot"])["source"]
    _,matrix,panel=cov.policies()
    slots,_=cov.inventory(matrix,panel,lock["decisions"])
    commands,validated=project(root,src,slots,actual)
    return src,slots,list(commands.values()),validated


def _trusted(root,src,slots,commands):
    jobs,plan=project(root,src,slots)
    same(list(jobs.values()),commands,"reviewed invalidation jobs")
    return plan


def produce(root,src,slots,commands,pin,prepared,index,preceding,invoke,clock=None):
    """One authorized slot only. The supervisor supplies protected setup and earlier stamps.

    invoke(step, stdout_path, stderr_path) has the b1_apps callback contract.
    Never infer permission to run from the presence of this descriptor.
    """
    from time import monotonic_ns
    import b1_itrace as t
    clock=clock or monotonic_ns
    c.pin(pin)
    need(type(index) is int and 0<=index<152 and len(preceding)==index,"serial slot identity")
    lo=clock()
    plan=_trusted(root,src,slots,commands)
    key0=list(plan.jobs)[index]
    job=plan.jobs[key0]
    run=plan.runs[key0]
    folder=root/job["output"]
    logs=folder/"logs"
    records=[]
    pending=None
    folder.mkdir(mode=0o700)
    try:
        t.setup(plan,prepared,lo)
        old=t.previous(plan,key0,preceding,pin,prepared,lo)
        logs.mkdir()
        for name,text in render(run).items():
            apps.put(folder/name,text.encode())
        layers={l["name"]:l for l in run["stack"]}
        last=None
        for step in specs(plan,key0):
            name=step["name"]
            group,tag=name.split("-",1)
            if group!=last:
                for mod,source in layers[group]["copies"].items():
                    f=mod+".lean"
                    apps.put(folder/group/f,apps.direct(folder/source/f).read_bytes())
                last=group
            if step["artifact"]:
                need((folder/step["artifact"]).exists()==tag.startswith("read-"),"pre-existing output")
            start=clock()
            pending=dict(startNs=start,step=step)
            status=invoke(apps.parse(c.encode(step)),logs/(name+".stdout"),logs/(name+".stderr"))
            rec=t.evidence(folder,step,start,clock(),status)
            records.append(rec)
            pending=None
            same(status,0,"failed stage "+name)
            if tag.startswith(("write-","read-")):
                # Do not elaborate an unexpected native unit even provisionally.
                stage=layers[group]
                mod=tag.split("-",1)[1]
                raw=apps.direct(folder/step["artifact"]).read_bytes().decode()
                t.envelope(key0,run,dict(stage,units={mod:stage["units"][mod]},copies={}),{mod:raw})
                if tag.startswith("read-"):
                    same(rec["files"][step["artifact"]],records[-2]["files"][step["artifact"]],"changed readback")
        view=t.check_role(plan,key0,prepared,records,lo,clock(),old,False)
        t.precheck(plan,key0,view,old)
        apps.validate_tools(prepared["sdk"])
        hi=clock()
        receipt=t.seal(plan,key0,pin,prepared,lo,hi,records,old,view)
        raw=c.encode(receipt)+b"\n"
        apps.put(folder/"receipt.json",raw)
        return dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=c.digest(raw))
    except Exception as exc:
        failure=dict(command=key(job),review=pin,setup=key(prepared),startNs=lo,endNs=clock(),
                     steps=records,pending=pending,error=type(exc).__name__)
        apps.put(folder/"failed.json",c.encode(failure)+b"\n")
        raise


def check(root,src,slots,commands,pin,auth,setup_stamp,stamps,*,batches=None,expected=None):
    """Bind setup, worker and optional scope observations to a single reviewed command series."""
    import b1_isupport as support
    import b1_icharge as meter
    same(c.pin(pin),c.pin(auth.request.review),"worker and preparation review")
    need((batches is None)==(expected is None),"incomplete independent meter")
    plan=_trusted(root,src,slots,commands)
    prepared,bill=support.check(plan,auth,setup_stamp)
    costs=resources=None
    if batches is not None:
        costs,resources=meter.pack(plan,prepared,setup_stamp,stamps,batches,expected)
    report=_workers(plan,pin,prepared,stamps,costs)
    same(bill["elapsedNs"],report["cost"]["setupNs"],"shared setup accounting")
    report["setupBreakdown"]=bill
    report["exclusiveResources"]=resources
    return report


def _workers(plan,pin,prepared,stamps,accounting):
    import b1_itrace as t
    same(len(stamps),len(plan.jobs),"stamp count")
    t.setup(plan,prepared,stamps[0]["startNs"])
    observed={}
    last=0
    for k,stamp in zip(plan.jobs,stamps,strict=True):
        old=observed[t.prior(plan.runs[k])] if t.prior(plan.runs[k]) else None
        value=t.one(plan,k,pin,prepared,stamp,last,old)
        t.precheck(plan,k,value,old)
        observed[k]=value
        last=stamp["endNs"]
    result=t.merge(plan,observed)
    result["cost"]=t.prices(plan,prepared,observed,accounting)
    result["controls"]=t.controls(plan,prepared,observed)
    apps.validate_tools(prepared["sdk"])
    return result
