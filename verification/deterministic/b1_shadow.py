"""Bounded A5 occurrence comparison. Commands are descriptions for a serial supervisor.

The only CLI is a read-only witness of a false fallback guard. Replay is
always delegated to the approved process callback, never executed here.
"""
from pathlib import Path
import os
import re
import sys
import time

_saved = sys.path[:]
_prior = sys.modules.get("verify")
try:
    ROOT = Path.cwd()
    BASE = Path("verification/deterministic")
    sys.path[:0] = [str(ROOT/BASE),str(ROOT)]
    import b1_overlap as o
    from b1_overlap import cov, key, need, same, digest, w
    from verification.deterministic.occurrences import verify as v
    sys.modules["verify"] = v   # run.py is also a standalone CLI
    from verification.deterministic.occurrences import run as occ
    from predecessor import lock
finally:
    if _prior is None:
        sys.modules.pop("verify",None)
    else:
        sys.modules["verify"] = _prior
    sys.path[:] = _saved

SELF = BASE/"b1_shadow.py"
OCC = BASE/"occurrences"
PROBE = OCC/"Shadow.lean"
ROW = "shadow"
SCHEMA = "theseus.b1-shadow/1"
MATRIX = "208b99151480a21901fbe35915ebb5521470659dfa334e7000f13074752abfc6"
CASE = "scalar.000-reference"
ARMS = ("isolated","immutable-base","shared-graph")
GUARD = "no identical import pair in A5"
LABELS = (*ARMS,"guard")
LIMIT = dict(seconds=90,rssMiB=4608)
PINS = {
    PROBE:"6b4a7c114aced981d1bbbd59044e20fbc49f033d938355dedb9b68f1f60c0d1c",
    OCC/"verify.py":"14b98ab52699178003262555a44fd46c21326a82229caf72474fbe32624d46a0",
    OCC/"run.py":"4395ca6ee466141701ce3d41fcdfc3ba9024a6fd2c06a089e7ec167c4da63671",
    BASE/"b1_overlap.py":"d6bd4cc291621aa2393ab47c59116bde53d7eab1dc62b6cb48f155c8e5a7d8c8",
    Path("lean-toolchain"):"8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
}


def inputs():
    return sorted(set([SELF,*PINS,*o.inputs(),Path("verification/continuation/predecessor.py"),
                       Path("scripts/framework_accept.py"),Path("scripts/framework_replay.py")]))


def sources(src):
    o.sources(src)
    need(Path(__file__).resolve()==ROOT/SELF and v.ROOT==ROOT and
         Path(occ.__file__).resolve()==ROOT/OCC/"run.py" and occ.validate is v.validate,
         "uninstalled occurrence reader")
    for module,path in ((v,OCC/"verify.py"),(v.framework_accept,Path("scripts/framework_accept.py")),
                        (v.framework_replay,Path("scripts/framework_replay.py")),
                        (sys.modules[lock.__module__],Path("verification/continuation/predecessor.py"))):
        same(str(Path(module.__file__).resolve()),str(ROOT/path),"reader location")
    same(list(v.ARMS),[*ARMS,"controls"],"shadow recipe")
    for path in inputs():
        p = ROOT/path
        need(p.resolve()==p,"indirect shadow input")
        found = digest(p)
        same(found,src["files"][str(path)]["sha256"],"snapshot "+str(path))
        if path in PINS:
            same(found,PINS[path],"reviewed "+str(path))


def selection(matrix):
    row, = [r for r in matrix["rows"] if r["id"]==ROW]
    same(key(row),MATRIX,"shadow row")
    slots = list(cov.slots(dict(matrix,rows=[row]),[]))
    same([[s[k] for k in "case arm order trial protocol output lane condition cohort input".split()] for s in slots],
         [[case,a,i,1,"shadow","first","serial",None if case=="a5" else GUARD,"public","legacy"]
          for case in ("a5","identical") for i,a in enumerate(ARMS)],"ordered A5 and conditional arms")
    return {"slot/"+s["slot"]:s for s in slots}


def trial(root):
    return root/o.RUN/"trial"


def stage(root):
    # A single identity across observations, also for the resolved Program file.
    return root/"shadow-isolated/objects"


def prefix():
    return (Path.home()/".elan/toolchains/leanprover--lean4---v4.37.1").resolve()


def roots(root):
    src = trial(root)/"engine/current"
    return [*(src/".lake/packages"/n/".lake/build/lib/lean" for n in ("Qq","batteries","iris/Iris")),
            src/".lake/build/lib/lean",prefix()/"lib/lean"]


def environment():
    env = o.environment()
    # Mirror the pilot child, including the restricted environment of framework_accept.
    env.pop("LANG")
    return dict(env,PATH=str(prefix()/"bin")+":"+env["PATH"],CXX="g++",CLANGXX="clang++-22",
                CARGO_BUILD_JOBS="1",CARGO_INCREMENTAL="0")


def command(root,arm):
    if arm=="guard":
        return [sys.executable,"-I","-B",str(SELF),"guard",str(root)], o.environment()
    need(arm in v.ARMS,"unknown shadow arm")
    argv = [str(prefix()/"bin/lean"),"-j1","--run",str(ROOT/PROBE),arm,str(trial(root)/"fresh/checked/root")]
    return argv,dict(environment(),LEAN_PATH=os.pathsep.join(map(str,[stage(root),*roots(root)])))


def jobs(root,src,slots):
    need(root.is_absolute() and root.resolve()==root and not root.is_relative_to(ROOT) and
         not ROOT.is_relative_to(root) and not set(":\n\r\\").intersection(str(root)),"external output")
    sources(src)
    chosen = {k:s for k,s in slots.items() if s["row"]==ROW}
    same(list(chosen.items()),list(selection(cov.policies()[1]).items()),"complete shadow selection")
    keys,rev = list(chosen),src["commit"]
    result = []
    for i,arm in enumerate(LABELS):
        ids = [keys[i]] if i<3 else keys[3:]
        argv,env = command(root,arm)
        rules = [dict(policy=key(chosen[k]),lane="serial",revision=rev) for k in ids]
        result.append(dict(keys=ids,revision=rev,policy=key(rules),lane="serial",
                           condition=chosen[ids[0]]["condition"],argv=argv,env=env,output="shadow-"+arm))
    return result


def routes(commands,actual):
    previous = actual[o.CHECK]["wave"]
    for job in commands:
        wave = actual[job["keys"][0]]["wave"]
        need(type(wave) is int and previous<wave,"shadow barriers")
        for i,k in enumerate(job["keys"]):
            r = actual[k]
            same([r[f] for f in ("kind","output","command","wave","ordinal")],
                 ["driver",job["output"],key(job),wave,i],"reviewed shadow command")
        previous = wave


def approved(release,snapshot,plan,review,pin,root):
    actual = dict(cov.check(release,snapshot,plan,review,pin)["final"])
    auth = cov.read(review,pin)
    src = cov.read(snapshot,auth["snapshot"])["source"]
    commands = jobs(root,src,selection(cov.policies()[1]))
    for job in o.jobs(root,src):
        for i,k in enumerate(job["keys"]):
            r = actual[k]
            same([r["kind"],r["command"],r["output"],r["ordinal"]],
                 ["driver",key(job),job["output"],i],"required overlap binding")
    routes(commands,actual)
    return src,commands,auth["ceiling"]


def integer(x,minimum=0):
    need(type(x) is int and minimum<=x<2**63,"invalid count")
    return x


def file(path):
    need(path.resolve(strict=True)==path and path.is_file() and path.stat().st_nlink==1,"unsafe file "+str(path))
    return path


def pilot(root,src,pin,stamps,ceiling):
    """Only the current independently verified overlap job is eligible."""
    report = o.check(root,src,o.jobs(root,src),pin,stamps,ceiling)
    folder = trial(root)
    ctx = o.read(folder/"context.json")
    same(ctx["environment"],environment(),"A5 kernel process environment")
    same(ctx["tools"]["prefix"],str(prefix()),"A5 toolchain")
    same(ctx["resolver"]["lean_path"],os.pathsep.join(map(str,roots(root))),"ordered A5 bases")
    ref,tool,bases,original,stable = v.reference(folder)
    same([str(tool),list(map(str,bases)),str(original)],
         [str(prefix()),list(map(str,roots(root))),str(folder/"fresh/checked/root")],"resolver binding")
    pair = ref["cases"][CASE]
    args = {a["name"]:a for a in pair["arguments"]}
    same([a["name"] for a in pair["arguments"]],sorted(ref["files"]),"complete case-local arguments")
    for role in v.ROLES:
        same([args[role]["constants"],args[role]["imports"]],
             [len(v.ROOTS[role]),[x["module"] for x in v.direct()]],"serial role "+role)
    same([report["revision"],report["review"],report["cases"],report["modules"],report["receipts"]],
         [src["commit"],pin,23,137,[s["sha256"] for s in stamps]],"authenticated A5")
    # The serial commands and original inventory remain independently required.
    identity = dict(pilot=key(report),reference=key(ref),inputs=ref["inputs"],case=CASE,
                    files=ref["files"],serial=pair,source=key(src),lean=digest(tool/"bin/lean"),
                    probe=digest(ROOT/PROBE),python=digest(Path(sys.executable).resolve()))
    return identity,stable


def staged(root,identity,writing):
    objects = stage(root)
    occ.stage(trial(root)/"fresh/checked/root",objects,identity["files"],writing)
    for name in v.STAGE:
        file(objects/(name+".olean"))
        need(not any(os.path.lexists(base/(name+".olean")) for base in roots(root)),
             "ambiguous staged root "+name)


def strict(row):
    """Physical order and JSON types before comparing and traversing any graph."""
    need(type(row["newBase"]) is bool,"new-base flag")
    integer(row["cacheHits"])
    integer(row["eligibility_ns"],1)
    parts = {}
    for i,part in enumerate(row["parts"]):
        cov.fields(part,"module files effective constants entries imports")
        integer(part["constants"])
        integer(part["entries"])
        need(type(part["module"]) is bool and isinstance(part["imports"],list),"part schema")
        for edge in [part["effective"],*part["imports"]]:
            cov.fields(edge,"module isMeta importAll isExported")
            need(type(edge["module"]) is str and all(type(edge[k]) is bool for k in
                 ("importAll","isMeta","isExported")),"import flag")
        m = part["effective"]["module"]
        need(m not in parts,"duplicate module")
        parts[m] = i
    for occr in row["roots"]:
        cov.fields(occr,"index name kind disposition axioms closure required forbidden")
        integer(occr["closure"],1)
        integer(occr["index"])
    kinds = {"theorem","definition","opaque","axiom","inductive","constructor","recursor","quotient"}
    for name,origin,kind,edges in row["nodes"]:
        need(type(name) is str and bool(name) and kind in kinds and
             (origin==row["role"] or origin in parts) and
             type(edges) is list and all(type(e) is str for e in edges),"unsupported graph node")
    for name in (v.FIT,v.PROVIDER if row["role"]=="Body" else v.SPEC):
        want = "definition" if name==v.SPEC else "theorem"
        need(any(r["name"]==name and r["kind"]==want for r in row["roots"]),"key root kind "+name)
    ordered = [(parts[m],integer(i)) for m,i,*_ in row["origins"]]
    need(ordered==sorted(ordered),"import occurrence order")


def measurement(root,arm,rows,isolated,elapsed):
    need(arm in ARMS and (isolated is None)==(arm=="isolated"),"missing or spurious reference")
    same([row["role"] for row in rows],list(v.ROLES),"shadow roles")
    for row in rows:
        strict(row)
    # measurements checks ordered imports, occurrence dispositions, shadowed
    # payloads, required/forbidden graph closures, per-node axioms, sibling
    # exclusion, overlap and the exact immutable-base / external graph boundary.
    details,timing,axioms = occ.measurements(rows,arm,stage(root),isolated)
    used = timing["eligibility_ns"]+sum(timing["totals_ns"].values())
    need(used<=elapsed,"phase time outside process")
    # The Python resolution check additionally derives the authorized physical
    # path of every import, including the ordered server/private and IR parts.
    files = v.resolution(rows[0]["parts"],[stage(root),*roots(root)])
    info = dict(arm=arm,case=CASE,details=details,clocks=timing,otherNs=elapsed-used,
                modules=len(rows[0]["parts"]),parts=len(files),bytes=sum(p.stat().st_size for p in files),
                visibility=key(rows[0]["parts"]),axioms=key(axioms),
                graph=key([{k:row[k] for k in occ.STATIC} for row in rows]))
    return info,axioms


def inventory(index,done):
    names = [label+suffix for label in tags(index) for suffix in (".stdout",".stderr")]
    if not index:
        names += ["objects/"+name+".olean" for name in v.STAGE]+["axioms.json"]
    return names+(["receipt.json"] if done else [])


def tags(index):
    return [LABELS[index]]+(["controls"] if index==2 else [])


def rows_at(root,tag):
    folder = root/("shadow-"+("shared-graph" if tag=="controls" else tag))
    lines = file(folder/(tag+".stdout")).read_text().splitlines()
    need(not file(folder/(tag+".stderr")).read_bytes(),"unexpected diagnostic "+tag)
    return [occ.parse(x) for x in lines]


def witness(root):
    """Pure child for the conditional owner. Existence alone refutes the guard."""
    rows = rows_at(root,"isolated")
    summary,axioms = measurement(root,"isolated",rows,None,LIMIT["seconds"]*10**9)
    same(axioms,o.read(file(stage(root).parent/"axioms.json")),"per-node assumptions")
    for arm in ARMS[1:]:
        other,data = measurement(root,arm,rows_at(root,arm),rows,LIMIT["seconds"]*10**9)
        for field in ("graph","visibility","details","modules","bytes","parts","axioms"):
            same(other[field],summary[field],"isolated comparison "+field)
        same(data,axioms,"role assumptions")
    control, = rows_at(root,"controls")
    return dict(condition=GUARD,triggered=False,case=CASE,roles=list(v.ROLES),controls=key(occ.controls(control)),
                imports=v.direct(),graph=summary["graph"],visibility=summary["visibility"],
                roots=sum(len(x) for x in v.ROOTS.values()),fallbackExecutions=0,credits=0)


def steps(root,index):
    for tag in tags(index):
        argv,env = command(root,tag)
        yield dict(name=tag,argv=argv,env=env,cwd=str(ROOT),limits=dict(LIMIT))


def event(folder,step,observed,left,right):
    tag = step["name"]
    lo,hi = integer(observed["startNs"],1),integer(observed["endNs"],1)
    need(left<=lo<hi<=right and hi-lo<=LIMIT["seconds"]*10**9,"child chronology or limit")
    peak = integer(observed["peakKiB"],1)
    need(peak<=1024*LIMIT["rssMiB"],"child RSS limit")
    expected = dict(**step,exit=0,startNs=lo,endNs=hi,userUs=integer(observed["userUs"]),
                    systemUs=integer(observed["systemUs"]),peakKiB=peak,
                    stdout=digest(file(folder/(tag+".stdout"))),stderr=digest(file(folder/(tag+".stderr"))))
    same(observed,expected,"process identity "+tag)
    return hi


def record(root,identity,job,index,pin,predecessors,lo,hi,events,writing):
    need(integer(lo,1)<integer(hi,1) and predecessors[-1]["endNs"]<=lo,"owner chronology")
    folder = root/job["output"]
    prior = lo
    for step,obs in zip(steps(root,index),events,strict=True):
        prior = event(folder,step,obs,prior,hi)
    same([events[0][f] for f in ("argv","env")],[job["argv"],job["env"]],"outer descriptor")
    arm = LABELS[index]
    if index==3:
        row, = rows_at(root,"guard")
        same(row,witness(root),"conditional witness")
        observation = dict(witness=row,skipped=job["keys"],reason="eligible A5 pair")
    else:
        iso = rows_at(root,"isolated") if index else None
        elapsed = events[0]["endNs"]-events[0]["startNs"]
        report,axioms = measurement(root,arm,rows_at(root,arm),iso,elapsed)
        path = stage(root).parent/"axioms.json"
        if writing and not index:
            w.write(path,axioms)
        same(o.read(file(path)),axioms,"assumption inventory")
        observation = dict(replay=report)
        if index==2:
            control, = rows_at(root,"controls")
            observation["controls"] = occ.controls(control)
    w.c.exact(folder,inventory(index,not writing))
    return dict(schema=SCHEMA,review=pin,index=index,command=key(job),keys=job["keys"],
                previous=[s["sha256"] for s in predecessors],startNs=lo,endNs=hi,exit=0,
                events=events,identity=identity,observed=observation,credits=0,acceptance=False)


def chain(root,identity,commands,pin,a5,before):
    """Always read the entire prefix in order, re-deriving every event and role report."""
    records = []
    for i,stamp in enumerate(before):
        job = commands[i]
        path = file(root/job["output"]/"receipt.json")
        data = cov.read(path,stamp["sha256"])
        lo,hi = data["startNs"],data["endNs"]
        same(stamp,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(path)),"outer stamp")
        same(data,record(root,identity,job,i,pin,a5+before[:i],lo,hi,data["events"],False),"shadow receipt")
        records.append(data)
    return records


def validate_context(root,src,commands,pin,a5,before,ceiling):
    need(type(a5) is list and len(a5)==2 and type(before) is list and len(before)<=4,"receipt scope")
    same(commands,jobs(root,src,selection(cov.policies()[1])),"authorized commands")
    identity,stable = pilot(root,src,pin,a5,ceiling)
    if before:
        staged(root,identity,False)
    records = chain(root,identity,commands,pin,a5,before)

    def finish():
        staged(root,identity,False)
        sources(src)
        stable()
        same(o.evidence(root),cov.read(root/o.CHECK/"receipt.json",a5[1]["sha256"])["evidence"],
             "pilot drift")
        for job,stamp in zip(commands,before):
            same(digest(file(root/job["output"]/"receipt.json")),stamp["sha256"],"receipt drift")
    return identity,records,finish


def produce(root,src,commands,pin,a5,before,index,invoke,*,ceiling,clock=time.monotonic_ns):
    """Caller supplies authenticated A5 and earlier shadow stamps. No process launcher here."""
    need(type(index) is int and index==len(before)<4,"missing earlier shadow observation")
    need(type(ceiling) is int and ceiling in o.SLOTS,"pilot ceiling")
    start = clock()
    with lock(trial(root)/"lock"):
        identity,_,finish = validate_context(root,src,commands,pin,a5,before,ceiling)
        predecessors = a5+before
        need(start>=predecessors[-1]["endNs"],"overlap before shadow")
        need(all(not os.path.lexists(root/j["output"]) for j in commands[index:]),"preexisting output")
        job = commands[index]
        folder = root/job["output"]
        folder.mkdir(mode=0o700)
        history,pending = [],"staging"
        try:
            staged(root,identity,not index)
            for step in steps(root,index):
                tag = pending = step["name"]
                out,err = (folder/(tag+"."+suffix) for suffix in ("stdout","stderr"))
                with out.open("xb") as stdout,err.open("xb") as stderr:
                    lo = clock()
                    usage = invoke(dict(step),stdout,stderr)
                    hi = clock()
                cov.fields(usage,"exit userUs systemUs peakKiB")
                item = dict(**step,**usage,startNs=lo,endNs=hi,stdout=digest(out),stderr=digest(err))
                history.append(item)
                event(folder,step,item,lo,hi)
                staged(root,identity,False)
            pending = "readback"
            finish()
            data = record(root,identity,job,index,pin,predecessors,start,clock(),history,True)
            end = clock()
            need(end>=data["endNs"],"nonmonotonic post-processing")
            data["endNs"] = end
            path = folder/"receipt.json"
            w.write(path,data)
            return dict(command=key(job),startNs=start,endNs=end,exit=0,sha256=digest(path))
        except BaseException as exc:
            w.write(folder/"failed.json",dict(command=key(job),review=pin,startNs=start,endNs=clock(),
                                               events=history,pending=pending,error=type(exc).__name__))
            raise


def check(root,src,commands,pin,a5,before,*,ceiling):
    need(len(before)==4,"all four owners required")
    with lock(trial(root)/"lock"):
        identity,records,finish = validate_context(root,src,commands,pin,a5,before,ceiling)
        finish()
    charges = []
    for d in records:
        steps_cost = [dict(name=x["name"],wallNs=x["endNs"]-x["startNs"],peakKiB=x["peakKiB"],
                           userUs=x["userUs"],systemUs=x["systemUs"]) for x in d["events"]]
        elapsed = d["endNs"]-d["startNs"]
        charges.append(dict(owner=d["keys"][0],elapsedNs=elapsed,processes=steps_cost,
                            additionalNs=elapsed-sum(x["wallNs"] for x in steps_cost)))
    return dict(schema=SCHEMA,status="checked-shadow",review=pin,context=key(identity),costs=charges,
                selection=CASE,active=[d["observed"]["replay"] for d in records[:3]],
                controls=records[2]["observed"]["controls"],conditional=records[3]["observed"],
                receipts=[d["sha256"] for d in before],a5=[d["sha256"] for d in a5],
                adoption=False,acceptance=False,credits=0)


if __name__=="__main__":
    need(sys.flags.isolated and sys.dont_write_bytecode and Path(__file__).resolve()==ROOT/SELF,
         "installed guard only")
    need(len(sys.argv)==3 and sys.argv[1]=="guard","expected guard ROOT")
    print(cov.encode(witness(Path(sys.argv[2]))).decode())
