"""Direct matched panel observations. Only a supervisor can prepare and run an owner."""
from collections import defaultdict
import json
import math
import os
from pathlib import Path
import re
import shutil
from statistics import mean, median
import sys
from time import monotonic_ns
from types import ModuleType, SimpleNamespace

ROOT = Path.cwd()
BASE = "verification/deterministic/"
SELF = BASE + "b1_panel.py"
sys.path.insert(0, str(ROOT / BASE))
try:
    import b1_coverage as c
    import b1_current_build as build
    from b1_coverage import key, need, fields, encode, digest
    from b1_current_build import same
finally:
    sys.path.pop(0)

SCHEMA = "theseus.b1-direct-panel/1"
METER = "scripts/framework_measure.py"
INV = "verification/inventory.json"
PLAN = "verification/measurement-framework.json"
LEGACY = "verification/measurement-legacy.json"
PASSES = ["fresh", "repeat"]
ROWS = {"noise": ["B0a", "B0b"], "impact": ["B0", "B1"]}
LIB = ".lake/build/lib/lean"
READERS = [SELF, *(BASE + f for f in ("b1_order.py", "b1_coverage.py", "b1_current_build.py",
                                      "b1_snapshot.py", "baseline-policy.json", c.MATRIX, c.PANEL)),
           METER, INV, LEGACY, PLAN, "tests/LogicDependencies.lean", "lake-manifest.json",
           "lean-toolchain", "lakefile.toml", "docs/LogicVersion.sha256"]
FAIL = b"one or more stages failed, retained in evidence\n"


def bytes_at(p):
    need(p.resolve(strict=True) == p and p.is_file() and p.stat().st_nlink == 1, "indirect file " + str(p))
    return p.read_bytes()


def read(p):
    def unique(items):
        obj = dict(items)
        need(len(obj) == len(items), "duplicate field")
        return obj
    v = json.loads(bytes_at(p), object_pairs_hook=unique)
    encode(v)
    return v


def row_keys(slots):
    """Independently enumerate the forty pass keys without consuming submitted plans."""
    found = [k for k, s in slots.items() if s["row"] in ROWS]
    result = []
    for row, arms in ROWS.items():
        for trial in range(1, 6):
            for order, arm in enumerate(arms if trial % 2 else arms[::-1]):
                for label in PASSES:
                    ident = dict(row=row, case="fixed", history=None, edit=None, size=None,
                                 protocol="paired", trial=trial, order=order, arm=arm, output=label)
                    h = key(ident)
                    k = "slot/" + h
                    s = slots[k]
                    same({n:s[n] for n in ident}, ident, "crossover identity")
                    same([s["slot"], s["lane"], s["condition"], s["cohort"], s["replay"]],
                         [h, "serial", None, "known", ["panel"]], "panel policy")
                    result.append(k)
    same(found, result, "crossover sequence")
    return result


def bind(root, src, slots, pair, launch):
    first = slots[pair[0]]
    revision = src["commit"] if first["arm"] == "B1" else launch["launch"]
    pin = launch["preservation"][c.PANEL]
    parts = [dict(policy=key(dict(slots[k], panel=pin)), lane="serial", revision=revision) for k in pair]
    output = "panel-{row}-{trial}-{arm}".format(**first)
    folder = root / output
    # Both versions execute B0's frozen harness, including B0's launch-only link fixtures.
    b0 = root / "panel-inputs/b0"
    env = dict(build.environment(), TMPDIR=str(folder/"tmp"), THESEUS_PROJECT=str(folder/"project"),
               THESEUS_BASELINE=str(root/"panel-inputs/launch"), THESEUS=str(folder/"theseus"))
    argv = [sys.executable, "-I", "-B", str(b0/METER), "run", str(b0/PLAN), str(folder/"meter")]
    return dict(keys=pair, output=output, argv=argv, env=env, lane="serial", condition=None,
                revision=revision, policy=key(parts))


def jobs(root, src, slots):
    need(root.is_absolute() and root.is_dir() and root.resolve() == root and not root.is_relative_to(ROOT)
         and not re.search(r"[\s:\\\x00{}]", str(root)), "external root")
    need(Path(__file__).absolute() == ROOT/SELF, "install the panel adapter")
    for module, name in [(build,"current_build"),(c,"coverage"),(c.order,"order"),(build.snap,"snapshot")]:
        need(Path(module.__file__).resolve()==ROOT/BASE/("b1_"+name+".py"),"shadowed reader")
    for name in READERS:
        same(build.digest(ROOT/name), src["files"][name]["sha256"], name)
    launch, matrix, panel = c.policies()
    # A recipe change requires versioning and another independent review.
    for name in [METER, PLAN, INV, LEGACY]:
        same(src["files"][name]["sha256"], panel["inputs"][name], "frozen " + name)
    ids = row_keys(slots)
    same([slots[k] for k in ids], [s for s in c.slots(matrix, []) if s["row"] in ROWS], "slot policies")
    return [bind(root, src, slots, ids[i:i+2], launch) for i in range(0, 40, 2)]


def routes(slots, jobs, reviewed):
    ids, last = row_keys(slots), 0
    for i, job in enumerate(jobs):
        pair = ids[i*2:i*2+2]
        same(job["keys"], pair, "atomic meter owner")
        wave = reviewed[pair[0]]["wave"]
        need(type(wave) is int and wave > last, "serial panel")
        for j,k in enumerate(pair):
            r = reviewed[k]
            same([r["kind"],r["ordinal"],r["wave"],r["command"],r["output"]],
                 ["driver",j,wave,key(job),job["output"]], "supervisor route")
        last = wave
    need(len(jobs) == 20, "panel owners")


def approved(release, snapshot, plan, review, pin, root):
    routes_seen = dict(c.check(release, snapshot, plan, review, pin)["final"])
    lock = c.read(review, pin)
    src = c.read(snapshot, lock["snapshot"])["source"]
    _, matrix, panel = c.policies()
    slots, _ = c.inventory(matrix, panel, lock["decisions"])
    commands = jobs(root, src, slots)
    routes(slots, commands, routes_seen)
    return src, slots, commands


def source_map(folder):
    """Project or pristine B0 archive. Only the explicit Lake dependency/build store is external."""
    need(folder.resolve(strict=True) == folder and folder.is_dir(), "project path")
    files = {}
    def on_error(error):
        raise error
    for visit, dirs, names in os.walk(folder, onerror=on_error):
        at = Path(visit)
        need(all(not (at/d).is_symlink() for d in dirs), "indirect source directory")
        if at == folder and ".lake" in dirs:
            dirs.remove(".lake")
        for name in names:
            rel = (at/name).relative_to(folder).as_posix()
            need(".git" not in Path(rel).parts and ".olean" not in Path(rel).suffixes, "not a source export")
            files[rel] = digest(bytes_at(at/name))
    return files


def project_id(folder, src, job):
    launch, _, panel = c.policies()
    project = folder / "project"
    files = source_map(project)
    if job["revision"] == launch["launch"]:
        same(key(files), panel["all_sources"], "B0 source set")
    else:
        same(job["revision"], src["commit"], "B1 revision")
        same(files, {k:r["sha256"] for k,r in src["files"].items()}, "B1 source set")
    for rel in [METER, PLAN, INV, LEGACY]:
        same(files[rel], panel["inputs"][rel], "measured plan")
    manifest = read(project/"lake-manifest.json")
    entries = manifest["packages"]
    same([manifest["packagesDir"], len(entries), {e["name"]:e["rev"] for e in entries}],
         [".lake/packages", len(build.PINS), build.PINS], "dependency pins")
    same((project/"lean-toolchain").read_text().strip(), build.LEAN, "toolchain")
    return files, entries


def fixed(folder, job):
    """Shared inputs are *sources*. Measured project objects never cross an arm boundary."""
    b0 = folder.parent / "panel-inputs/b0"
    _, _, panel = c.policies()
    need(not os.path.lexists(b0/".lake"), "built meter export")
    same(key(source_map(b0)), panel["all_sources"], "frozen meter export")
    original = Path(job["env"]["THESEUS_BASELINE"])
    plan, inv = read(b0/PLAN), read(b0/INV)
    # 8772193 contributes only the declaration-move inputs. Authority for the
    # archive revision itself belongs to the supervisor.
    for rel in plan["extractions"]:
        same(build.digest(original/rel), inv["files"][rel], "original moved declaration")
    m = ModuleType("frozen_panel_meter")
    m.__file__ = str(b0/METER)
    data = bytes_at(ROOT/METER)
    same(digest(data), panel["inputs"][METER], "local meter reader")
    # Execute reviewed *local* reader bytes only. The false path of measure
    # below may not invoke tools, query the environment or write a summary.
    exec(compile(data, str(ROOT/METER), "exec"), m.__dict__)
    m.ROOT = folder/"project"
    m.os = SimpleNamespace(environ=job["env"])
    m.subprocess, m.read, m.write = None, read, None
    same([m.HEARTBEATS, m.SECONDS], [25_000_000, 240], "meter limits")
    tasks = m.validate_plan(plan, inv)
    cases = []
    for case in plan["cases"]:
        a, = case["attempts"]
        t = tasks[case["id"]]
        commands = list(m.commands(case, a))
        for name in [*m.link_sources(case,t,inv), *(str(m.module_file(i["module"])) for i in case["imports"])]:
            same(build.digest(m.ROOT/name),inv["files"][name],"unmatched import")
        cases.append([case["id"],case["target"],t["kind"],t["family"],a["class"],a["claim"],
                      case["link"],key(commands)])
    same(cases,panel["cases"],"target, class, role, link or command")
    return m, plan, inv, panel


def objects(folder, files, entries):
    project = folder/"project"
    table = build.objects(project/LIB, files)
    need(all(str(Path(f).with_suffix(".olean")) in table for f in files
             if f.endswith(".lean") and (f.startswith("Theseus/") or f in ("Main.lean","Theseus.lean"))),
         "missing built project module")
    external = {}
    for e in entries:
        base = project/".lake/packages"/e["name"]/(e["subDir"] or "")
        external[e["name"]] = key(build.objects(base/LIB))
    cli = folder/"theseus"
    binary = project/build.CLI
    need(os.access(cli,os.X_OK) and cli.stat().st_nlink == 1 and not cli.samefile(binary), "CLI copy")
    same(build.digest(cli),build.digest(binary),"CLI digest")
    return dict(project=key(table), dependencies=external, cli=build.digest(cli))


def steps(folder, job):
    common = dict(build.environment(), TMPDIR=str(folder/"tmp"))
    cwd = str(folder/"project")
    for name, argv in zip(("iris","build","version"), build.COMMANDS, strict=True):
        yield dict(name=name, argv=argv, env=common, cwd=cwd)
    for action in ("run","report"):
        args = job["argv"].copy()
        args[4] = action
        yield dict(name=action, argv=args, env=job["env"], cwd=cwd)


def valid_time(x):
    return type(x) is int and x >= 0


def resources(r):
    fields(r,"exit cpuUs peakKiB loadStart loadEnd")
    need(type(r["exit"]) is int and valid_time(r["cpuUs"]) and valid_time(r["peakKiB"])
         and r["peakKiB"] > 0, "process counts")
    for load in (r["loadStart"],r["loadEnd"]):
        need(type(load) is list and len(load)==3 and all(type(x) in (int,float) and math.isfinite(x)
             and x>=0 for x in load), "machine load")


def raw(folder, step, start, end, measured):
    resources(measured)
    need(valid_time(start) and valid_time(end) and end > start, "step clock")
    name = step["name"]
    return dict(step=step, startNs=start, endNs=end, measured=measured,
                stdout=digest(bytes_at(folder/(name+".out"))), stderr=digest(bytes_at(folder/(name+".err"))))


def sampled(trace):
    """Same disjoint sample rule as framework_stress.profile_units. Small stages may have no samples."""
    total = 0
    def at(lst,n):
        need(type(lst) is list and type(n) is int and 0 <= n < len(lst), "profile index")
        return lst[n]
    for t in trace["threads"]:
        stack, samples, paths = t["stackTable"], t["samples"], []
        for frame,parent in zip(stack["frame"],stack["prefix"],strict=True):
            fn = at(t["frameTable"]["func"],frame)
            label = at(t["stringArray"],at(t["funcTable"]["name"],fn))
            paths.append((parent is not None and at(paths,parent)) or label.startswith(
                ("Elab.async","Elab.definition.value")))
        for index,w in zip(samples["stack"],samples["weight"],strict=True):
            need(type(w) in (int,float) and math.isfinite(w) and w>=0, "profile weight")
            if index is not None and at(paths,index):
                total += w
    return total / 1e6 if total else None


def stage_view(folder, recipe, r):
    """Augment checked() with RSS, budget and exact stage field checks."""
    name, cmd, dest = recipe
    same([r["stage"],r["command"]],[name,cmd],"stage recipe")
    duration, timeout, code = r["wall_s"],r["timeout"],r["returncode"]
    need(type(duration) in (float,int) and math.isfinite(duration) and duration>0 and
         type(code) is int and type(timeout) is bool and
         (not timeout or code == -9 and duration >= 240), "stage status")
    peak = r["peak_kib"]
    rss = folder/(name+".rss")
    raw_rss = bytes_at(rss) if rss.exists() else None
    lines = raw_rss.splitlines() if raw_rss else []
    reported = int(lines[-1]) if lines and lines[-1].isdigit() else None
    same(peak, reported, "raw RSS")
    need(code or peak and peak>0, "missing stage RSS")
    schema = "stage command returncode wall_s timeout log peak_kib"
    profile = None
    if dest and not code:
        schema += " bytes artifact"
        need(valid_time(r["bytes"]) and r["bytes"] > 0, "artifact size")
    if name in ("proof","adapter","link"):
        schema += " self_seconds"
        trace = folder/(name+".json")
        if trace.exists():
            schema += " heartbeat_profile"
            same(build.digest(trace),r["heartbeat_profile"],"profile digest")
            if not code:
                profile = sampled(read(trace))
    fields(r,schema)
    return dict(stage=name, wall_s=duration, peakKiB=peak, code=code, timeout=timeout,
                bytes=r.get("bytes"), sampledHb=profile, rss=None if raw_rss is None else digest(raw_rss))


def direct_tree(folder):
    """Check the meter overlay without traversing links to shared build products."""
    result = {}
    for path in folder.rglob("*"):
        if path.is_symlink():
            trial, *rest = path.relative_to(folder).parts
            need(rest and re.fullmatch(r"[0-9]{3}-0-(fresh|repeat)",trial), "indirect trial folder")
            target = (folder.parent/"project"/LIB).joinpath(*rest)
            need(path.readlink()==target and target.resolve(strict=True)==target, "wrong overlay target")
            result[str(path.relative_to(folder))] = ["ambient", str(target)]
        elif not path.is_dir():
            need(path.is_file() and path.stat().st_nlink==1, "reused or indirect measurement")
            result[str(path.relative_to(folder))] = build.digest(path)
    return key(result)


def identities(groups, cases):
    same([g["pass"] for g in groups], PASSES, "pass order")
    for group in groups:
        stamped = [[r[n] for n in ("id","target","kind","family","class","claim","link","recipe")]
                   for r in group["targets"]]
        same(stamped,cases,"target coverage or attribution")


def meter_view(folder, job, m, plan, inv, panel, steps_taken):
    dest = folder/"meter"
    names = [f"{i:03d}-0-{p}" for i in range(27) for p in PASSES]
    same(sorted(p.name for p in dest.iterdir()),
         sorted([*names,"summary.json","inputs.json","machine.json"]), "measurement folders")
    inventory = direct_tree(dest)
    result = m.measure(plan,inv,dest,False)
    raw_report = (json.dumps(result,indent=2,sort_keys=True)+"\n").encode()
    failed = any(r["failure"] for r in result["rows"])
    for name, step in zip(("run","report"),steps_taken[-2:],strict=True):
        same(step["measured"]["exit"],int(failed),"meter exit")
        need(bytes_at(folder/(name+".out"))==raw_report and
             bytes_at(folder/(name+".err"))==(FAIL if failed else b""), "meter streams")
    need(bytes_at(dest/"summary.json")==raw_report, "raw summary")
    info = read(dest/"machine.json")
    fields(info,"cli cli_sha256 tools platform cpu cpus python threads stage_timeout_s memory_bytes pins")
    same([info["cli"],info["threads"],info["stage_timeout_s"]],
         [job["env"]["THESEUS"],1,240], "machine options")
    same(sorted(info["tools"]),["clang++-22","lake","lean"],"host tools")
    measured = read(dest/"inputs.json")
    same(measured["plan"],plan,"plan inputs")
    tasks = m.comparison(inv)
    groups = [dict(key=k, targets=[], **{"pass":label}) for k,label in zip(job["keys"],PASSES,strict=True)]
    for i,(r,sub) in enumerate(zip(result["rows"],names,strict=True)):
        case = plan["cases"][i//2]
        a, = case["attempts"]
        path = dest/sub
        rows = read(path/"stages.json")
        recipes = list(m.commands(case,a))
        data = [stage_view(path,recipes[j],x) for j,x in enumerate(rows)]
        same(r["pass"],PASSES[i%2],"pass assignment")
        same([r["attempt"],r["eligible"],r["claim"],r["adapter"]],[0,True,a["claim"],a.get("adapter")],
             "trial role")
        need((r["failure"] and data[-1]["code"]) or
             (not r["failure"] and data[-1]["stage"]=="audit" and not data[-1]["code"]), "terminal result")
        t = tasks[r["id"]]
        groups[i%2]["targets"].append(dict(r,link=case["link"],recipe=key(recipes),folder=sub,
                audit=build.digest(path/"Trial.lean"), typePin=inv["signatures"][r["target"]],
                support=dict(rules=a["rules"],hints=a["hints"],adapters=t["adapters"],controls=t["controls"]),
                stages=key(rows), charges=data))
    identities(groups,panel["cases"])
    total = sum(r["wall_s"] for r in result["rows"])
    run = steps_taken[-2]
    need(total*1e9 <= run["endNs"] - run["startNs"],"stage charges exceed interval")
    return dict(host={k:v for k,v in info.items() if k not in ("cli","cli_sha256")},
                inputs=key(measured), meterFiles=inventory, passes=groups, failed=failed)


def provenance(job, src):
    launch = c.policies()[0]
    return dict(revision=job["revision"],tree=src["tree"] if job["revision"]==src["commit"] else launch["tree"],
                canonical=launch["canonical"], canonicalTree="7716ae9739a6b70f55f986ab6747018e0e2a593e",
                reader=launch["launch"],packages=build.PINS)


def before(index, previous, commands):
    need(type(index) is int and 0 <= index < 20, "panel index")
    if not index:
        need(previous is None,"first meter owner")
        return None,0
    need(previous["command"]==key(commands[index-1]) and valid_time(previous["endNs"])
         and re.fullmatch("[a-f0-9]{64}",previous["sha256"]), "preceding stamp")
    return previous["sha256"], previous["endNs"]


def assemble(folder, src, job, pin, previous, start, export, actions):
    fields(export,"endNs origin seal")
    same(export["origin"],provenance(job,src),"export identity")
    last = export["endNs"]
    need(valid_time(start) and valid_time(last) and 0 < start < last and
         re.fullmatch("[a-f0-9]{64}",export["seal"]), "export or provenance seal")
    for step,r in zip(steps(folder,job),actions,strict=True):
        same(raw(folder,step,r["startNs"],r["endNs"],r["measured"]),r,"step receipt")
        need(last <= r["startNs"],"overlap")
        last = r["endNs"]
        if step["name"] not in ("run","report"):
            same(r["measured"]["exit"],0,"failed preparation")
    files,entries = project_id(folder,src,job)
    artifacts = objects(folder,files,entries)
    view = meter_view(folder,job,*fixed(folder,job),actions)
    return dict(schema=SCHEMA, job=job, review=pin, previous=previous, startNs=start, export=export,
                sources=key(files), built=artifacts, steps=actions, view=view,
                replay=dict(required="panel",perTrial=False,acknowledged=False))


def stamp(receipt):
    return dict(command=key(receipt["job"]), startNs=receipt["startNs"], endNs=receipt["endNs"],
                sha256=digest(encode(receipt)+b"\n"), status="stopped" if receipt["view"]["failed"] else "observed")


def save(p, obj):
    with p.open("xb") as out:
        out.write(encode(obj)+b"\n")


def produce(root, src, slots, commands, pin, index, preceding, prepare, invoke, clock=monotonic_ns):
    """No implicit process calls. Supervisor owns the export, stage launches and clocks."""
    same(commands,jobs(root,src,slots),"approved jobs")
    previous,end = before(index,preceding,commands)
    job = commands[index]
    folder = root/job["output"]
    folder.mkdir(mode=0o700)
    lo,records,export,step = clock(),[],None,None
    try:
        need(lo>0 and lo>=end,"overlapping panel export")
        project = folder/"project"
        (folder/"tmp").mkdir()
        origin = provenance(job,src)
        seal = prepare(json.loads(encode(origin)),project)
        export = dict(origin=origin,endNs=clock(),seal=seal)
        need(re.fullmatch("[a-f0-9]{64}",seal),"preparation seal")
        files,entries = project_id(folder,src,job)
        pkgs = project/".lake/packages"
        need(pkgs.resolve(strict=True)==pkgs and sorted(p.name for p in pkgs.iterdir())==sorted(build.PINS)
             and all((pkgs/name).resolve(strict=True)==pkgs/name for name in build.PINS)
             and not os.path.lexists(project/".lake/build") and not os.path.lexists(project/"fuzz/target")
             and not any(project.rglob("*.olean")) and not any((project/".lake/packages").rglob(".lake")),
             "prebuilt objects")
        fixed(folder,job)
        for st in steps(folder,job):
            name = st["name"]
            if name=="run":
                shutil.copy2(project/build.CLI,folder/"theseus")
                products = objects(folder,files,entries)
                need(not os.path.lexists(folder/"meter"),"reused trial")
            start = clock()
            step = dict(startNs=start,step=st)
            info = invoke(json.loads(encode(st)),folder/(name+".out"),folder/(name+".err"))
            records.append(raw(folder,st,start,clock(),json.loads(encode(info))))
            step = None
            if name in ("run","report"):
                need(info["exit"] in (0,1),"unrecognized meter failure")
            else:
                same(info["exit"],0,"failed cold build")
        data = assemble(folder,src,job,pin,previous,lo,export,records)
        same(products,data["built"],"build mutations")
        data["endNs"] = clock()
        save(folder/"receipt.json",data)
        return stamp(data)
    except Exception as ex:
        save(folder/"failed.json",dict(command=key(job),review=pin,previous=previous,startNs=lo,endNs=clock(),
                                      export=export,steps=records,pending=step,error=type(ex).__name__))
        raise


def summarize(slots, commands, receipts, panel):
    """Pair only counterpart passes. Charge all stopped attempts, report no truncated win."""
    ids = row_keys(slots)
    same([k for j in commands for k in j["keys"]],ids,"pass reservations")
    end, prev, seals, fingerprints, inputs = 0, None, set(), set(), {}
    pairs, costs = [], []
    for job,r in zip(commands,receipts,strict=True):
        view = r["view"]
        same(r["job"],job,"arm identity")
        same(r["previous"],prev,"chain")
        same(view["failed"],any(t["failure"] is not None for g in view["passes"] for t in g["targets"]),
             "censored status")
        same(r["replay"],dict(required="panel",perTrial=False,acknowledged=False),"replay scope")
        need(r["startNs"]>=end and r["endNs"]>r["startNs"],"panel clock")
        end,prev = r["endNs"],stamp(r)["sha256"]
        same(view["host"],receipts[0]["view"]["host"],"machine or options changed")
        signature = [r["sources"],view["inputs"]]
        same(inputs.setdefault(job["revision"],signature),signature,"changed implementation or support")
        need(r["export"]["seal"] not in seals,"reused export")
        seals.add(r["export"]["seal"])
        identities(view["passes"],panel["cases"])
        same([group["key"] for group in view["passes"]],job["keys"],"pass owner")
        for group in view["passes"]:
            fp = key([[s["wall_s"] for s in row["charges"]] for row in group["targets"]])
            need(fp not in fingerprints,"duplicate stage times")
            fingerprints.add(fp)
        metrics = {x["step"]["name"]:dict(wallNs=x["endNs"]-x["startNs"],**x["measured"]) for x in r["steps"]}
        costs.append(dict(owner=job["keys"][0],receipt=prev,wallNs=end-r["startNs"],steps=metrics,
                          exportNs=r["export"]["endNs"]-r["startNs"]))
    selected = set(panel["selection"]["tasks"])
    effects, ratios = defaultdict(list), defaultdict(list)
    for a,b in zip(receipts[::2],receipts[1::2],strict=True):
        for x,y in zip(a["view"]["passes"],b["view"]["passes"],strict=True):
            s,t = slots[x["key"]],slots[y["key"]]
            family = s["row"]
            baseline,other = ROWS[family]
            same([s["trial"],family,s["output"]],[t["trial"],t["row"],t["output"]],"counterpart")
            if s["arm"]!=baseline:
                x,y = y,x
            same([slots[g["key"]]["arm"] for g in (x,y)],[baseline,other],"opponents")
            totals = defaultdict(lambda:[0.,0.])
            failed,delta = set(),[]
            for l,r in zip(x["targets"],y["targets"],strict=True):
                ok = not (l["failure"] or r["failure"])
                delta.append(l["wall_s"]-r["wall_s"] if ok else None)
                role = l["kind"]
                scopes = ["all","all/"+role,"all/"+role+"/"+l["family"]]
                if l["id"] in selected:
                    scopes += ["panel","panel/"+role,"panel/"+role+"/"+l["family"]]
                for scope in scopes:
                    if not ok:
                        failed.add(scope)
                    totals[scope][0] += l["wall_s"]
                    totals[scope][1] += r["wall_s"]
            for scope,(left,right) in totals.items():
                index = family,s["output"],scope
                effects[index].append(None if scope in failed else left-right)
                ratios[index].append(None if scope in failed else (left-right)/left)
            pairs.append(dict(row=family,trial=s["trial"],order=[s["arm"],t["arm"]],output=s["output"],
                              baseline=x["key"],other=y["key"],wallDeltaSeconds=delta,
                              charges=dict(totals),incomplete=sorted(failed)))
    contrasts = []
    for family,label,scope in sorted(effects):
        if family=="impact":
            noise,impact = (effects[k,label,scope] for k in ROWS)
            need(len(noise)==len(impact)==5,"unpaired repetition")
            complete = None not in noise+impact
            rel = ratios[family,label,scope]
            stats = (dict(minimum=min(rel),median=median(rel),mean=mean(rel),maximum=max(rel),
                          regressed=[i for i,x in enumerate(rel,1) if x<0]) if complete else None)
            contrasts.append(dict(scope=scope,output=label,b0aMinusB0b=noise,b0MinusB1=impact,
                                   relativeWallChanges=rel,relativeWallSummary=stats,
                                   medianAbsoluteNoise=median(map(abs,noise)) if complete else None,
                                   medianImpact=median(impact) if complete else None))
    return dict(schema=SCHEMA,scope="known-matched-timing-only",acceptance=False,replayCredit=0,
                impactVerdict=None,costs=costs,pairs=pairs,contrasts=contrasts,
                failedOwners=[r["job"]["keys"][0] for r in receipts if r["view"]["failed"]])


def check(root,src,slots,commands,pin,stamps):
    """Process-free, read-only recount. Stamps are authenticated externally, never inferred from disk."""
    same(commands,jobs(root,src,slots),"panel commands")
    receipts = []
    for i,(job,signed) in enumerate(zip(commands,stamps,strict=True)):
        prior,end = before(i,stamps[i-1] if i else None,commands)
        folder = root/job["output"]
        need(not os.path.lexists(folder/"failed.json"),"incomplete attempt")
        path = folder/"receipt.json"
        data = c.read(path,signed["sha256"])
        same(stamp(data),signed,"supervised observation")
        lo,hi = signed["startNs"],signed["endNs"]
        need(valid_time(lo) and valid_time(hi) and end<=lo and hi>data["steps"][-1]["endNs"],"owner interval")
        actual = assemble(folder,src,job,pin,prior,lo,data["export"],data["steps"])
        same(data,dict(actual,endNs=hi),"recount")
        same(digest(bytes_at(path)),signed["sha256"],"receipt drift")
        receipts.append(data)
    return summarize(slots,commands,receipts,c.policies()[2])
