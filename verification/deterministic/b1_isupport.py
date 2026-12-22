"""Preparation for b1_icontrol. No subprocess API and no standalone authorization."""
from dataclasses import dataclass
from pathlib import Path
from time import monotonic_ns
import re
import sys

import b1_edit_support as origin
import b1_icontrol as x
import b1_itrace as t
from b1_icontrol import c, apps, key, need, same

V = c.versions
SCHEMA = "theseus.b1-invalidation-support/1"
LOCAL = (*x.NATIVE, *x.SUPPORT)
STAGE = "invalidation-support"
AUTH = ("isupport", "icharge", "edit_support")
ORIGINS = ("Theseus", "Iris", "Qq", "Batteries", "system")
NS = {
    "Accumulator": "Accumulator", "OwnerDestroy": "OwnerDestroy", "Shift": "ShiftTest",
    "CountSelection": "Theseus.Tests.CountSelection", "CountRuns": "Theseus.Tests.CountRuns",
    "Compare": "Pair.Edits", "Reset": "OwnerReset", "Replace": "OwnerReset.Replace",
    "ReuseReset": "OwnerReset.Replay", "BindingRead": "Theseus.Framework.Revalidate.BindingRead",
    "Observers": "Observers", "GetterPlan": "GetterPlan", "ResetPrefix": "OwnerReset.Relocated",
    "WideClient": "OwnerReset.Wide.Client", "WidePublish": "OwnerReset.Wide.Init",
    "tests.framework.diagnostics.Site": "Theseus.Tests.Diagnostics.DiagnosticSite",
    **dict.fromkeys(("WideModel", "WideFrame", "WideDestroy", "WideBoundary", "IdleWide"), "OwnerReset.Wide"),
    **dict.fromkeys(("WideReplace", "WideCall"), "OwnerReset.Wide.Checked"),
    **dict.fromkeys(("IdleNarrow", "IdleBody", "IdleChallenge"), "OwnerReset.Idle"),
}


@dataclass(frozen=True)
class Trust:
    """Protected inputs supplied by the supervisor, never extracted from an observation."""
    request: origin.Request
    receipt: Path
    pin: str
    inputs: tuple
    clock_sha: str


@dataclass
class Layout:
    root: Path
    units: dict
    staged: dict
    graph: dict
    layers: dict
    order: list
    sdk: list
    tops: list


def imports(text):
    # The same restricted header policy as b1_sdk.support_modules.
    names = re.findall(r"^import ([A-Za-z0-9_.']+)$", text, re.M)
    lines = text.splitlines()
    same(lines[:len(names)], ["import "+n for n in names], "nonstandard import header")
    need(not any(re.match(r"\s*(?:(?:public|meta|all)\s+)*import\b", line)
                 for line in lines[len(names):]), "late import")
    return names


def translations(files):
    same(sorted(files), sorted(V.HEADERS), "public input tree")
    pairs = {}
    for m in x.NATIVE:
        side = m.removeprefix("Edit")
        state = dict(files=files, roots=V.BASE[side][1], policy=dict.fromkeys(V.POLICY, False),
                     getter="original")
        if m != side:
            state = V.edit(state, side, {"A":"reachable-definition","B":"add-local-and-charge"}[side])
        name = "Pair." + (m.lower() if m == side else "edit"+side)
        u = dict(V.native(state, side), module=m, program=name)
        c.paths(u, state["files"])
        pairs[m] = (u, state["files"])
    return pairs


def graph_for(src, roots):
    """Dependency order. No application modules or unidentified local roots."""
    seen, active = {}, set()

    def visit(m):
        if m in seen or m.partition(".")[0] in t.EXTERNAL:
            return
        need(m not in active and origin.MODULE.fullmatch(m), "cycle or bad module "+m)
        need(m in LOCAL or m.startswith("Theseus.") and not m.startswith("Theseus.Applications."),
             "unapproved input "+m)
        active.add(m)
        text = x.HEAD if m in x.NATIVE else apps.get(src, x.SUPPORT.get(m, apps.file(m))).decode()
        names = imports(text)
        for name in names:
            visit(name)
        active.remove(m)
        seen[m] = names

    for n in sorted(roots):
        visit(n)
    return seen


def subset(graph, roots):
    seen, todo = set(), list(roots)
    while todo:
        m = todo.pop()
        if m not in seen and m.partition(".")[0] not in t.EXTERNAL:
            seen.add(m)
            todo.extend(graph[m])
    return seen


def view(part):
    return "views/" + key(part["support"])


def layout(plan):
    root = plan.root/STAGE
    direct = {view(part):part["support"] for run in plan.runs.values() for part in run["stack"]}
    graph = graph_for(plan.src, {n for ns in direct.values() for n in ns})
    order = [m for m in graph if m in LOCAL]
    same(sorted(order), sorted(LOCAL), "unreachable support")
    sdk = [m for m in graph if m not in LOCAL]
    tops = sorted(set(LOCAL) - {d for ds in graph.values() for d in ds})
    same(sorted(subset(graph,tops)), sorted(graph), "uncovered dependency")
    layers = {v:sorted(subset(graph,ns)) for v,ns in sorted(direct.items())}
    need(all(not any(n in graph for n in part["order"])
             for run in plan.runs.values() for part in run["stack"]), "worker shadows support")
    units = translations({f:apps.get(plan.src,f).decode() for f in V.HEADERS})
    staged = {"src/"+apps.file(n):apps.get(plan.src,p) for n,p in x.SUPPORT.items()}
    for m, (_,files) in units.items():
        base = "inputs/"+m+"/"
        staged.update({base+f:text.encode() for f,text in
                       dict(files, **{"lean-toolchain":apps.TOOL+"\n",
                                      "lakefile.toml":'name = "invalidationInput"\n'}).items()})
    return Layout(root,units,staged,graph,layers,order,sdk,tops)


def worker_env(root, work, part):
    stage = root/STAGE
    env = apps.env(work)
    env["LEAN_PATH"] = ":".join(map(str,[work,stage/view(part),stage/"sdk",*apps.CHAIN[1:]]))
    return env


def specs(d):
    root = d.root
    env = apps.env(root)
    env["LEAN_PATH"] = ":".join(map(str,[root/"lib",root/"sdk",*apps.CHAIN[1:]]))
    def step(tag,args,artifact=None,cwd=root):
        cmd = [apps.CLOCK,"-f","%M","-o",root/"logs"/(tag+".rss"),*args]
        return dict(name=tag,argv=list(map(str,cmd)),env=env,cwd=str(cwd),seconds=240,artifact=artifact)
    for m,(u,_) in d.units.items():
        out = "src/"+apps.file(m)
        argv = [apps.CLI,"import",u["source"],root/out,"--name",u["program"],"--library","--declarations",
                *(v for r in u["roots"] for v in ("--include",r))]
        yield step("write-"+m,[*argv,"--write"],out,root/"inputs"/m)
        yield step("read-"+m,argv,out,root/"inputs"/m)
    for m in d.order:
        out = "lib/"+apps.file(m,".olean")
        yield step("build-"+m,[apps.LEAN,"-j1","-DElab.async=false","-R",root/"src",
                               "-o",root/out,root/"src"/apps.file(m)],out)
    inv = [apps.LEAN,"-j1","--run",x.ROOT/apps.INSPECT]
    yield step("imports",[*inv,*d.order,*d.sdk])
    for m in d.tops:
        yield step("closure-"+m,[*inv,"--closure",m])
    yield step("kernel",[apps.KERNEL,"-v",*d.order])


def descriptor(plan,d,auth):
    return dict(schema=SCHEMA,review=c.pin(auth.request.review),origin=c.pin(auth.pin),
                timer=c.pin(auth.clock_sha),snapshot=key(plan.src),workers=key(plan.jobs),
                output=STAGE,root=str(d.root),inputs={f:c.digest(b) for f,b in d.staged.items()},
                native={n:u for n,(u,_) in d.units.items()},graph=d.graph,views=d.layers,steps=list(specs(d)))


def authorize(plan,d,auth,before):
    x.validate_location(plan.src)
    for short in AUTH:
        name = "b1_"+short
        path = x.ROOT/x.BASE/(name+".py")
        apps.get(plan.src,path.relative_to(x.ROOT))
        if name in sys.modules:
            need(Path(sys.modules[name].__file__).resolve() == path, "module shadow "+name)
    need(origin.direct(plan.root).is_dir(), "not a directory")
    r = auth.request
    need((r.project,r.prefix,r.clang)==(x.ROOT,apps.PREFIX,Path("/usr/bin/clang++-22")) and
         all(not plan.root.is_relative_to(p) and not p.is_relative_to(plan.root) for p in (r.project,r.prefix)),
         "origin mismatch")
    inv = origin.verify(auth.receipt,auth.pin,plan.src,r,auth.inputs,before_ns=before)
    need(tuple(inv.roots[n] for n in ORIGINS)==apps.CHAIN, "wrong installed SDK")
    paths = {"theseus":apps.CLI,"lean":apps.LEAN,"leanchecker":apps.KERNEL,
             "lake":apps.PREFIX/"bin/lake","clang++-22":r.clang}
    tools = {str(path):inv.require_tool(name,path) for name,path in paths.items()}
    timer = origin.tool(apps.CLOCK)
    same([timer["path"],timer["resolved"],timer["sha256"]],
         [str(apps.CLOCK),str(apps.CLOCK),c.pin(auth.clock_sha)],"timer")
    tools[str(apps.CLOCK)] = timer["sha256"]
    local = set(LOCAL) | {n for run in plan.runs.values() for p in run["stack"] for n in p["order"]}
    for n in local:
        need(all(apps.file(n,".olean") not in table for table in inv.libraries.values()),"prior "+n)
    return inv,tools


def members(modules,table):
    """Copy only the reviewed module heads and their installed companions."""
    out = {}
    for m in modules:
        for suffix in origin.COMPANIONS:
            path = apps.file(m,suffix)
            if suffix == ".olean" or path in table:
                out[path] = c.pin(table[path])
    return out


def views(d,lib):
    return {v+"/"+f:h for v,ns in d.layers.items()
            for f,h in members([m for m in ns if m in LOCAL],lib).items()}


def copy_file(src,dest,pin):
    data = apps.direct(src).read_bytes()
    same(c.digest(data), pin, "source changed "+str(src))
    apps.put(dest,data)
    dest.chmod(0o400)


def stage(d,sdk):
    (d.root/"logs").mkdir()
    (d.root/"lib").mkdir()
    for f,b in d.staged.items():
        apps.put(d.root/f,b)
    for f,h in sdk.items():
        copy_file(apps.CHAIN[0]/f,d.root/"sdk"/f,h)
    for m in d.order:
        (d.root/"lib"/apps.file(m,".olean")).parent.mkdir(parents=True,exist_ok=True)


def distribute(d):
    lib = origin.files(d.root/"lib")
    same(lib, members(d.order,lib), "stale support")
    for name in lib:
        (d.root/"lib"/name).chmod(0o400)
    for rel,h in views(d,lib).items():
        copy_file(d.root/"lib"/rel.split("/",2)[2],d.root/rel,h)


def native(d,logs):
    """The regular six readbacks plus the edit cuts from pair/edits.py."""
    texts, summaries = {}, {}
    for m,(u,files) in d.units.items():
        dest = d.root/"src"/apps.file(m)
        ack = f"Checked {u['source']} as {u['program']} in {dest}\n"
        for mode in ("write-","read-"):
            same(logs[mode+m],ack,"native acknowledgement")
        text = apps.direct(dest).read_bytes().decode()
        texts[m] = text
        summaries[m] = c.translation_envelope(u,text,files,u["program"])
    for side,index,extra in [("A",[9,10,11,12],[]),("B",[4],["d5"])]:
        before,after = texts[side],texts["Edit"+side]
        def functions(text):
            part = text.split(" : Theseus.Program :=\n")[1].split("\n  records :=")[0]
            return re.split(r'(?=\{ name := ")',part)[1:]
        def ids(text):
            return set(re.findall(r'\bid := "(d[0-9]+)"',text))
        changes = [i for i,(v,w) in enumerate(zip(functions(before),functions(after),strict=True)) if v!=w]
        same(changes,index,"edit body cut")
        need(ids(before)<=ids(after),"lost binder")
        same(sorted(ids(after)-ids(before)),extra,"additional binder")
        same(summaries[side]["declarations"],summaries["Edit"+side]["declarations"],"declaration labels")
    return summaries


def claims(d,m):
    if m in x.NATIVE:
        return []
    local = re.findall(r"^#print axioms (\S+)$",d.staged["src/"+apps.file(m)].decode(),re.M)
    need(bool(local)==(m in NS),"review print scope "+m)
    return [NS[m]+"."+name.replace("«","").replace("»","") for name in local]


def reports(d,logs):
    by_mod = {}
    for m in d.order:
        used = {}
        for n,line in zip(claims(d,m),logs["build-"+m].splitlines(),strict=True):
            text = line.replace("«","").replace("»","")
            r = re.fullmatch("'"+re.escape(n)+r"' depends on axioms: \[([A-Za-z., ]+)\]",text)
            need(r or text==f"'{n}' does not depend on any axioms","axiom output "+n)
            axioms = r[1].split(", ") if r else []
            need(len(axioms)==len(set(axioms)) and set(axioms)<=apps.AXIOMS and n not in used,
                 "unexpected axiom "+n)
            used[n] = axioms
        by_mod[m] = used
    same(sorted(logs["kernel"].splitlines()),sorted("replaying "+n for n in d.order),"exact replay")
    return by_mod


def external(name):
    ns = name.partition(".")[0]
    need(ns in t.EXTERNAL,"unsupported external "+name)
    return ns if ns in ORIGINS else "system"


def object_path(d,m):
    return d.root/("lib" if m in LOCAL else "sdk")/apps.file(m,".olean")


def edges(d,logs,inv):
    census = {}
    for n,line in zip([*d.order,*d.sdk],logs["imports"].splitlines(),strict=True):
        name,path,size,raw = line.split("\t")
        same([name,path],[n,str(object_path(d,n))],"module origin "+n)
        need(re.fullmatch(r"0|[1-9]\d*",size),"constant count")
        deps = raw.split()
        same([f for f in deps if f not in ("Init","Init.Prelude")],d.graph[n],"compiled imports "+n)
        census[n] = int(size)
    roots = {}
    for m in d.tops:
        seen = {}
        expected = subset(d.graph,[m])
        for line in logs["closure-"+m].splitlines():
            n,p = line.split("\t")
            need(n not in seen and origin.MODULE.fullmatch(n),"duplicate or malformed module")
            if n in d.graph:
                same(p,str(object_path(d,n)),"closure resolution")
            else:
                ns = external(n)
                rel = apps.file(n,".olean")
                same(p,str(inv.roots[ns]/rel),"external object location")
                c.pin(inv.libraries[ns][rel])
            seen[n] = p
        same(sorted(set(seen)&d.graph.keys()),sorted(expected),"transitive object cut "+m)
        need({"Init",*(f for n in expected for f in d.graph[n])}<=seen.keys(),"unresolved import")
        roots[m] = key(seen)
    return dict(constants=census,roots=roots)


def restrict_layer(plan,part,paths):
    # Reconstruct this particular transitive graph from the trusted source roster.
    if not hasattr(plan,"_igraph"):
        plan._igraph = layout(plan)
    d = plan._igraph
    required = d.layers[view(part)]
    same(sorted(n for n in paths if n not in part["order"] and n.partition(".")[0] not in t.EXTERNAL),
         required,"unapproved or missing support")
    need({f for n in required for f in d.graph[n]}<=paths.keys(),"incomplete import path")
    for n,p in paths.items():
        if n in part["order"]:
            continue
        if n in LOCAL:
            base = d.root/view(part)
        elif n in d.graph:
            base = d.root/"sdk"
        else:
            base = apps.CHAIN[ORIGINS.index(external(n))]
        same(p,str(base/apps.file(n,".olean")),"worker origin "+n)


def staged_tree(root,pins):
    # b1_sdk.tree shape, including all and only the necessary directories.
    directories = {str(p):None for name in pins for p in Path(name).parents if p!=Path(".")}
    same(sorted(directories),sorted(str(p.relative_to(root)) for p in root.rglob("*") if p.is_dir()),
         "unexpected SDK directory")
    return key({**pins,**directories})


def inspect(d,inv,sdk,events,lo,hi,reading):
    allowed = set(d.staged)
    for f,b in d.staged.items():
        need(apps.direct(d.root/f).read_bytes()==b,"staged bytes "+f)
    extra = {}
    for m in d.units:
        name = "inputs/"+m+"/lake-manifest.json"
        p = d.root/name
        if p.exists():
            raw = apps.direct(p).read_bytes()
            same(apps.parse(raw)["packages"],[],"unexpected package")
            extra[name] = c.digest(raw)
            allowed.add(name)
    metrics,logs,prev = {},{},lo
    for step,record in zip(specs(d),events,strict=True):
        tag = step["name"]
        data = [apps.direct(d.root/"logs"/(tag+"."+s)).read_bytes() for s in ("stdout","stderr","rss")]
        metrics[tag] = t.event_gate(step,record,prev,hi,*data)
        same(record,t.evidence(d.root,step,record["startNs"],record["endNs"],0),"event pins")
        same(len(record["files"]),3+int(bool(step["artifact"])),"event files")
        allowed.update(record["files"])
        logs[tag] = data[0].decode()
        prev = record["endNs"]
    same(origin.files(d.root/"sdk"),sdk,"restricted SDK or companions")
    lib = origin.files(d.root/"lib")
    same(lib,members(d.order,lib),"unexpected proof object")
    copies = views(d,lib)
    for folder,pins in [("sdk",sdk),("lib",lib)]:
        allowed.update(folder+"/"+f for f in pins)
    for rel,h in copies.items():
        same(origin.digest(d.root/rel),h,"visible proof copy "+rel)
        allowed.add(rel)
    if reading:
        allowed.add("receipt.json")
    apps.exact(d.root,allowed)
    for rel in (name for name in allowed if name.startswith(("lib/","sdk/","views/"))):
        need(not (d.root/rel).stat().st_mode & 0o222,"mutable proof "+rel)
    return dict(native=native(d,logs),reports=reports(d,logs),graph=edges(d,logs,inv),manifests=extra,
                sdk=staged_tree(d.root/"sdk",sdk),lib=lib,views=key(copies),measurements=metrics,
                bytesByRole={r:sum((d.root/f).stat().st_size for f in allowed if f.startswith(r+"/"))
                             for r in ("inputs","src","sdk","lib","views","logs")})


def receipt(job,events,view,lo,hi):
    return dict(schema=SCHEMA,command=key(job),startNs=lo,endNs=hi,steps=events,view=view,acceptance=False)


def produce(plan,auth,invoke,clock=monotonic_ns):
    """One separately supervised setup. No worker inputs read from an existing setup."""
    lo = clock()
    d = layout(plan)
    job = descriptor(plan,d,auth)
    need(origin.direct(plan.root).is_dir() and not plan.root.is_relative_to(x.ROOT),"indirect parent")
    d.root.mkdir(mode=0o700)
    events,pending = [],None
    try:
        inv,_ = authorize(plan,d,auth,lo)
        sdk = members(d.sdk,inv.libraries["Theseus"])
        stage(d,sdk)
        for step in specs(d):
            name = step["name"]
            if name=="build-"+d.order[0]:
                # Both invocations saw the exact same bytes. Check public provenance
                # and the two edit cuts before passing the generated files to Lean.
                summaries = {}
                for event in events:
                    rel = event["step"]["artifact"]
                    tag = event["step"]["name"]
                    same(event["files"][rel],origin.digest(d.root/rel),"stale readback "+rel)
                    summaries[tag] = apps.direct(d.root/"logs"/(tag+".stdout")).read_bytes().decode()
                native(d,summaries)
            if step["artifact"]:
                need((d.root/step["artifact"]).exists()==name.startswith("read-"),"pre-existing artifact")
            out,err,rss = [d.root/"logs"/(name+"."+s) for s in ("stdout","stderr","rss")]
            start = clock()
            pending = dict(step=step,startNs=start)
            status = invoke(apps.parse(c.encode(step)),out,err)
            end = clock()
            event = t.evidence(d.root,step,start,end,status)
            events.append(event)
            pending = None
            need(len(event["files"])==3+int(bool(step["artifact"])),"missing event output")
            t.event_gate(step,event,lo,end,out.read_bytes(),err.read_bytes(),rss.read_bytes())
        distribute(d)
        view = inspect(d,inv,sdk,events,lo,clock(),False)
        hi = clock()
        raw = c.encode(receipt(job,events,view,lo,hi))+b"\n"
        apps.put(d.root/"receipt.json",raw)
        return dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=c.digest(raw))
    except Exception as exc:
        failed = dict(command=key(job),startNs=lo,endNs=clock(),steps=events,pending=pending,
                      reason=str(exc),acceptance=False)
        apps.put(d.root/"failed.json",c.encode(failed)+b"\n")
        raise


def check(plan,auth,stamp):
    """Read only. Return exactly the existing worker ABI and a non-additive setup breakdown."""
    d = layout(plan)
    job = descriptor(plan,d,auth)
    path = apps.direct(d.root/"receipt.json")
    raw = path.read_bytes()
    lo,hi = t.verify_stamp(job,raw,stamp,auth.request.completed_ns)
    inv,tools = authorize(plan,d,auth,lo)
    sdk = members(d.sdk,inv.libraries["Theseus"])
    events = apps.parse(raw)["steps"]
    view = inspect(d,inv,sdk,events,lo,hi,True)
    need(raw==c.encode(receipt(job,events,view,lo,hi))+b"\n"==path.read_bytes(),"changed setup record")
    modules = {m:sdk[apps.file(m,".olean")] for m in d.sdk}
    prepared = dict(preparation=stamp["sha256"],finishedNs=hi,support=view["lib"],
                    sdk=dict(commit=plan.src["commit"],tools=tools,modules=modules,elapsedNs=hi-lo))
    t.setup(plan,prepared,hi)
    measures = view["measurements"]
    bill = dict(startNs=lo,endNs=hi,elapsedNs=hi-lo,stamp=stamp["sha256"],steps=measures,
                otherNs=hi-lo-sum(v["elapsedNs"] for v in measures.values()),
                peakKiB=max(v["peakKiB"] for v in measures.values()),storage=view["bytesByRole"],
                cpuNs=None,rawHeartbeats=None,acceptance=False)
    return prepared,bill
