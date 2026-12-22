"""The two public B1 live-snapshot experiments. Never a source of fresh acceptance."""
import argparse
from hashlib import sha256
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic_ns

BASE = "verification/deterministic/"
SELF = BASE + "b1_editor.py"
HERE = Path.cwd() / BASE
sys.path.insert(0, str(HERE))
try:
    import b1_edit_baseline as base
    from b1_edit_baseline import ROOT, LIB, arm, t, need, same, key, load, tree, digest
finally:
    sys.path.pop(0)

snap = base.bound.src.snapshots
EDIT = HERE / "editor"
SCHEMA = "theseus.b1-editor/1"
POLICY = "f8e95212f698c5f8d01ae09eccd7e186d8e156ee28e60c347bbfa4a06d6e6a97"
SIDES = {"edit-a": "A", "edit-b": "B"}
NAMES = "AccumulatorPublic Accumulator OwnerDestroy Shift Compare Count Reset Replace ReuseCount ReuseReset Observers ReceiptProfiles".split()
TOP = ["ReceiptProfiles", "ReuseCount", "ReuseReset", "Observers"]
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def validator():
    """Load the compatible original check without disturbing the flat choice.check import."""
    prior, paths = sys.modules.get("snapshots"), sys.path[:]
    try:
        sys.modules["snapshots"] = snap
        spec = importlib.util.spec_from_file_location("_b1_editor_data", EDIT/"check.py")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod
    finally:
        sys.path[:] = paths
        if prior is None:
            sys.modules.pop("snapshots", None)
        else:
            sys.modules["snapshots"] = prior


data = validator()


def slot(case):
    need(case in SIDES, "editor case")
    identity = dict(row="editor", case=case, edit=None, history=None, size=None, trial=1,
                    protocol="editor", arm="live-snapshot", order=0, output="first")
    return dict(identity, slot=key(identity), controls=["report:snapshot-credited-as-fresh"],
                replay=["parent"], lane="serial", policy=POLICY, cohort="maintenance", condition=None,
                input="domain-assisted")


def sources(slots):
    same(slots, [slot(c) for c in SIDES], "editor scope")
    return sorted({SELF, BASE+"editor/check.py", *base.sources()})


def paths(root, case):
    need(root.is_absolute() and root.resolve() == root and not root.is_relative_to(ROOT)
         and not re.search(r"[:\\\s]",str(root)), "external editor root")
    return root/("editor-"+slot(case)["slot"])


def descriptor(root, revision, current):
    case = current["case"]
    same(current, slot(case), "editor slot")
    spec = dict(policy=key(current), lane="serial", revision=revision)
    return dict(keys=["slot/"+current["slot"]], revision=revision, policy=key([spec]),
                lane="serial", condition=None, output=paths(root,case).name, env=arm.environment(),
                argv=[sys.executable, "-IB", SELF, "slot", str(root), case])


def bind(root, src, current):
    for obj, rel in [(sys.modules[__name__],SELF),(base,base.SELF),(snap,BASE+"editor/snapshots.py"),
                     (data,BASE+"editor/check.py")]:
        same(Path(obj.__file__).resolve()==ROOT/rel, True, "untrusted editor implementation")
    for name in sources([slot(c) for c in SIDES]):
        same(digest(ROOT/name),src["files"][name]["sha256"],"editor source "+name)
    return descriptor(root,src["commit"],current)


def project(root, src, slots, routes=None):
    selected = {k:s for k,s in slots.items() if s["row"]=="editor"}
    same(list(selected), ["slot/"+slot(c)["slot"] for c in SIDES], "editor order")
    jobs, wave = {}, 0
    for k,s in selected.items():
        jobs[k] = job = bind(root,src,s)
        if routes is not None:
            r = routes[k]
            same([r["command"],r["output"],r["ordinal"]],[key(job),job["output"],0],"editor reservation")
            need(type(r["wave"]) is int and r["wave"] > wave,"nonserial editor")
            wave = r["wave"]
    return jobs, {}


def tool():
    need((ROOT/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.37.1","editor toolchain")
    return Path(arm.environment()["PATH"].split(":")[0])/"lean"


def inputs():
    roots, pins = base.prerequisites()
    for f in (ROOT/SELF, EDIT/"check.py", tool().parents[1]/"lib/lean/libleanshared.so"):
        pins[str(f)] = digest(f)
    return roots, pins


def live_names(side):
    return "Generated"+side, "Receipt"+snap.PROOFS[side]


def versions(side, src):
    generated, parent = live_names(side)
    cur = snap.text(snap.source(parent))
    orig = snap.original(side, cur, snap.text(snap.source("Reuse"+snap.PROOFS[side])))
    return {generated: [snap.text(src/(f+".lean")) for f in (side,"Edit"+side)], parent: [orig,cur]}


def support_sources():
    files = {m:snap.source(m).read_bytes() for m in NAMES}
    files[base.UMBRELLA] = "".join("import "+m+"\n" for m in TOP).encode()
    return files


def object_set(pins):
    names = {f[:-6] for f in pins if f.endswith(".olean") and "/" not in f and pins[f]["path"].startswith("local/")}
    same(sorted(names), sorted([*base.NATIVE,*NAMES]), "editor dependency set")
    need(not any(f.partition(".")[0] in t.BLOCKED for f in pins),"old receipt or outcome on search path")


def compile_module(s, src, out, name, search, phase):
    obj = out/(name+".olean")
    stdout = s.job("build-"+name,phase,src,[*base.FLAGS,"-R",".","-o",obj,name+".lean"],
                   LEAN_PATH=search)
    need(not any(f in stdout for f in ("sorryAx","warning:","error:")),"compiler diagnostics "+name)
    for suffix in base.SUFFIXES:
        path = out/(name+suffix)
        if suffix==".olean" or path.exists():
            s.file(path)
    return stdout


def prepare(s, roots):
    """Rebuild only the public editor prerequisites. Exclude both old and edited parents."""
    src, objects = s.out/"source", s.out/"objects"
    if s.writing:
        objects.mkdir()
    search = os.pathsep.join(map(str,roots.values()))
    base.native(s,search)
    for side in SIDES.values():
        expected = snap.closure(base.pair.UNITS[side], ROOT)["files"]
        rel, old, new = base.edits.EDITS[side]
        path = str(base.pair.SRC/rel)
        for stem in (side,"Edit"+side):
            if stem!=side:
                expected[path] = snap.once(expected[path],old.decode(),new.decode())
            same(snap.closure(base.pair.UNITS[side],s.out/"inputs"/stem)["files"], expected, "different edit")
    files = support_sources()
    for name, content in files.items():
        s.file(src/(name+".lean"),content)
    names = [*base.NATIVE,*files]
    local = str(objects)+os.pathsep+search
    for name in names:
        compile_module(s,src,objects,name,local,"support")
    listing = s.job("closure","dependency",src,["lean","-j1","--run",t.INSPECT,"--closure",base.UMBRELLA],
                    LEAN_PATH=local)
    pins = base.closure(s,roots,set(names),listing)
    object_set(pins)
    s.file(s.out/"support.json",t.encode(pins))
    base.replay(s,"support-replay",s.out/"original",names[:-1])
    return pins


def prepare_work(s, side, docs):
    work = s.out/"work"
    need(not any((d/f).exists() for d in work.parents for f in ("lakefile.lean","lakefile.toml")),
         "unexpected enclosing project")
    if s.writing:
        (s.out/"tmp").mkdir()
    s.file(work/"lean-toolchain",(ROOT/"lean-toolchain").read_bytes())
    receipt = snap.PLANS[side]
    s.file(work/receipt,(ROOT/base.TEST/"receipts"/receipt).read_bytes())
    for name, pair in docs.items():
        for i, code in enumerate(pair,1):
            s.file(s.out/"versions"/f"{name}-{i}.lean",code)
        s.file(work/(name+".lean"),pair[0])


class LiveServer(snap.Server):
    """The bounded collector and server stay in the same jobcost process group."""
    def __init__(self, command, cwd, env, log):
        self.count = self.serial = 0
        self.notifications = []
        self.child = subprocess.Popen(command,cwd=cwd,env=env,
                                      stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=log)

    def abort(self):
        if self.child.poll() is None:
            self.child.kill()
            self.child.wait(timeout=3)


def session_env(folder):
    return dict(LEAN_PATH=str(folder/"original"/LIB),TMPDIR=str(folder/"tmp"))


def server_recipe(folder, side):
    return dict(command=[str(tool()),"--server","-j1"],cwd=str(folder/"work"),
                env=arm.environment()|session_env(folder), side=side,
                freshAcceptance=False,savings=None)


def collect(folder, side):
    """Child of the bounded session job. There is no connection to a preexisting editor."""
    work = folder/"work"
    meta = server_recipe(folder,side)
    docs = versions(side,folder/"source")
    with (folder/"server.stderr").open("xb") as log:
        meta["beginNs"] = monotonic_ns()
        server = LiveServer(meta["command"],work,meta["env"],log)
        try:
            meta["server"] = server.start(work)
            meta["readyNs"] = monotonic_ns()
            for name,pair in docs.items():
                uri = (work/(name+".lean")).as_uri()
                token = None
                for n,text in enumerate(pair,1):
                    payload = text if n==1 else snap.changes(*pair)
                    hover,goal = snap.probe(name,n,text)
                    start = monotonic_ns()
                    current,packet = server.observe(uri,n,payload,hover,goal,token)
                    need(current is not None and (n==1 or token==current),"different worker session")
                    token = current
                    packet.update(beginNs=start,endNs=monotonic_ns(),textHash=t.sha(text.encode()),
                                  changes=payload if n==2 else [])
                    t.write(folder/f"{name}-{n}.json",snap.encode(packet))
                server.send(method="textDocument/didClose",params={"textDocument":{"uri":uri}})
            server.close()
        finally:
            server.abort()
    meta["endNs"] = monotonic_ns()
    t.write(folder/"session.json",snap.encode(meta))


def duration(a,b):
    need(type(a) is int and type(b) is int and 0 < a < b, "invalid editor clock")
    return b-a


def snapshots(folder, side, docs, meta, packets, usage):
    """Only data checks. Disallow stale or crossed packets, fake accounting and fresh credit."""
    data.status(meta)
    data.rejected(lambda:data.status(dict(meta,freshAcceptance=True)),"editor credit")
    data.rejected(lambda:data.status(dict(meta,savings=1)),"editor credit")
    recipe = server_recipe(folder,side)
    same(sorted(meta),sorted([*recipe,"server","beginNs","readyNs","endNs"]),"server inventory")
    same({k:meta[k] for k in recipe},recipe,"different session")
    need(meta["server"]["serverInfo"]["name"]=="Lean 4 Server", "not a Lean server")
    startup = duration(meta["beginNs"],meta["readyNs"])
    live = duration(meta["beginNs"],meta["endNs"])
    need(usage["startNs"] <= meta["beginNs"] and meta["endNs"] <= usage["endNs"],"session outside command")
    same(list(docs),list(live_names(side)),"wrong document order")
    rows, previous, last = {}, {}, meta["readyNs"]
    fields = "wait reply publications progress symbol hover position goals interactiveGoalCount connected waitedNs queryNs beginNs endNs textHash changes".split()
    for name,pair in docs.items():
        same(len(pair),2,"editor document versions")
        for n in (1,2):
            id_ = f"{name}-{n}"
            pkt = packets[id_]
            same(sorted(pkt),sorted(fields),"packet fields")
            args = (side,name,n,folder/"work",pair)
            data.validate(pkt,*args)
            same(pkt["changes"],snap.changes(*pair) if n==2 else [],"different edit ranges")
            need(type(pkt["interactiveGoalCount"]) is int and type(pkt["wait"]["version"]) is int
                 and all(type(k["version"]) is int for k in pkt["publications"])
                 and all(type(k["textDocument"]["version"]) is int for k in pkt["progress"]),"packet types")
            elapsed = duration(pkt["beginNs"],pkt["endNs"])
            need(last<=pkt["beginNs"] and pkt["endNs"]<=meta["endNs"] and
                 pkt["waitedNs"]+pkt["queryNs"]<=elapsed,"overlapping snapshot")
            last = pkt["endNs"]
            rows[id_] = {k:pkt[k] for k in ("textHash","waitedNs","queryNs","beginNs","endNs")}
            previous[n] = pkt
    same(sorted(packets),sorted(rows),"snapshot inventory")
    rejected = data.controls(previous[1],previous[2],args)
    return dict(sessionNs=live,startupNs=startup,snapshots=rows,staleControls=rejected,
                controls={"report:snapshot-credited-as-fresh":["editor credit","savings"]},
                freshAcceptance=False,savings=None)


def observe(s,root,case,docs):
    side = SIDES[case]
    prepare_work(s,side,docs)
    log = s.job("live","editor",ROOT,[sys.executable,"-IB",SELF,"session",root,case],**session_env(s.out))
    same(log,"","collector stdout")
    packets = {}
    for name in (f"{doc}-{n}" for doc in docs for n in (1,2)):
        path = s.out/(name+".json")
        s.file(path)
        packets[name] = data.read(path)
    s.file(s.out/"session.json")
    s.file(s.out/"server.stderr")
    return snapshots(s.out,side,docs,data.read(s.out/"session.json"),packets,s.stages[-1]["usage"])


def parent(s, side, docs):
    """The editor buffers cannot feed this independent named proof check."""
    name = live_names(side)[1]
    src, obj = s.out/"parent", s.out/"parent-objects"
    if s.writing:
        obj.mkdir()
    receipt = snap.PLANS[side]
    s.file(src/receipt,(ROOT/base.TEST/"receipts"/receipt).read_bytes())
    raw = snap.source(name).read_bytes()
    same(raw.decode(),docs[name][1],"wrong current parent")
    code = s.file(src/(name+".lean"),raw)
    search = os.pathsep.join([str(obj),str(s.out/"original"/LIB)])
    log = compile_module(s,src,obj,name,search,"parent")
    names = [snap.PARENTS[side],"Observers.retained"+side]
    same(log.splitlines(),[f"'{decl}' depends on axioms: {AXIOMS}" for decl in names],"parent reports")
    replay = s.job("parent-replay","parent-replay",src,["leanchecker","-v",name],LEAN_PATH=search)
    same(replay.splitlines(),["replaying "+name],"parent replay")
    return dict(module=name,sha256=code,targets=names,object=digest(obj/(name+".olean")))


def stages_for(side):
    return [*((mode+"-"+name,"translation") for name in base.NATIVE for mode in ("write","read")),
            *(("build-"+name,"support") for name in (*base.NATIVE,*NAMES,base.UMBRELLA)),
            ("closure","dependency"),("support-replay","replay"),("live","editor"),
            ("build-"+live_names(side)[1],"parent"),("parent-replay","parent-replay")]


def accounting(side, stages, clock):
    """Exclusive command buckets. Snapshot intervals are observations inside the editor job."""
    same([(s["name"],s["phase"]) for s in stages],stages_for(side),"editor stage order")
    buckets = {}
    need(set(clock)=={"startNs","endNs"},"slot clock")
    elapsed = duration(clock["startNs"],clock["endNs"])
    last = clock["startNs"]
    for item in stages:
        usage = item["usage"]
        dt = duration(usage["startNs"],usage["endNs"])
        need(last<=usage["startNs"],"overlapping commands")
        last = usage["endNs"]
        charge = ("session-reload" if item["phase"]=="editor" else
                  "parent" if item["phase"] in ("parent","parent-replay") else "dependency-cost")
        row = buckets.setdefault(charge,dict(commands=0,wallNs=0,userUs=0,systemUs=0,peakKiB=0))
        row["commands"] += 1
        row["wallNs"] += dt
        for k in ("userUs","systemUs"):
            row[k] += usage[k]
        row["peakKiB"] = max(row["peakKiB"],usage["peakKiB"])
    same([s["name"] for s in stages if s["phase"]=="editor"],["live"],"one live session")
    same([s["phase"] for s in stages[-3:]],["editor","parent","parent-replay"],"parent after live edit")
    need(last<=clock["endNs"] and "dependency-cost" in buckets,"incomplete command accounting")
    return dict(charges=buckets,elapsedNs=elapsed,otherNs=elapsed-sum(v["wallNs"] for v in buckets.values()))


def process(root, case, *, writing=False):
    """Reconstruct all commands, paths, output inventories, clocks and controlled observations."""
    side = SIDES[case]
    folder = paths(root,case)
    need(root.is_dir() and root.resolve(strict=True)==root,"editor workspace")
    s = base.Session(folder,writing)
    clock = dict(startNs=monotonic_ns()) if writing else load(folder/"clock.json")
    roots, prior = inputs()
    pins = prepare(s,roots)
    docs = versions(side,folder/"source")
    observed = observe(s,root,case,docs)
    replayed = parent(s,side,docs)
    same(tree(folder/"original"/LIB),{k:v["sha256"] for k,v in pins.items()},"support drift")
    same(inputs()[1],prior,"editor inputs changed")
    t.jobcost.serial(s.records)
    if writing:
        clock["endNs"] = monotonic_ns()
        t.write(folder/"clock.json",t.encode(clock))
    s.file(folder/"clock.json")
    costs = accounting(side,s.stages,clock)
    files = tree(folder)
    if not writing:
        files.pop("report.json")
    need(files.keys()==s.expected,"editor output inventory")
    result = dict(schema=SCHEMA,slot=slot(case),inputs=prior,inventory=key(files),support=key(pins),
                  observed=observed,replay={"parent":replayed},clock=clock,stages=s.stages,costs=costs,
                  acceptance=False,freshAcceptance=False,savings=None)
    if writing:
        t.write(folder/"report.json",t.encode(result))
    else:
        same(load(folder/"report.json"),result,"editor report drift")
    return result


def run(root,case):
    result = process(root,case,writing=True)
    return dict(schema=SCHEMA,slot=result["slot"]["slot"],sha256=digest(paths(root,case)/"report.json"))


def checked_observation(root,src,current,job,stdout_pin):
    """The successful raw stdout digest belongs to this exact supervised command."""
    same(bind(root,src,current),job,"different editor command")
    case = current["case"]
    path = paths(root,case)/"report.json"
    stamp = dict(schema=SCHEMA,slot=current["slot"],sha256=digest(path))
    same(t.sha(t.encode(stamp)),stdout_pin,"supervisor pin")
    report = process(root,case)
    same(digest(path),stamp["sha256"],"changed editor receipt")
    return report


def main():
    need(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd()==ROOT and
         Path(__file__).absolute()==ROOT/SELF,"use python3 -IB from project root")
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument("action",choices=["slot","session"])
    parser.add_argument("root",type=Path)
    parser.add_argument("case",choices=list(SIDES))
    args = parser.parse_args()
    out = paths(args.root,args.case)
    env = arm.environment()
    if args.action=="session":
        env.update(session_env(out))
    need(all(os.environ.get(k)==v for k,v in env.items()),"editor environment")
    if args.action=="session":
        collect(out,SIDES[args.case])
    else:
        sys.stdout.buffer.write(t.encode(run(args.root,args.case)))


if __name__=="__main__":
    main()
