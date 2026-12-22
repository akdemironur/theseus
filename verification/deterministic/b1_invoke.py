"""One supervised controller for five One.lean pairs and their ten base reservations."""
from collections import Counter
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_coverage as coverage
from b1_coverage import key, need
from development import workflow as w
from development.workflow import same, digest

BASE = Path("verification/deterministic")
SELF = BASE / "b1_invoke.py"
AUDIT = BASE / "invoke-audit"
SOURCE = Path("tests/framework/invoke")
SCHEMA = "theseus.b1-invoke/1"
FROZEN = {"expected.json": "acbce9e183c268c3d351a83d626472fb7f5bdeef0537024bad9b9772c664c526",
          "active/jobs.json": "cecad2eda33a3aadbf9feb99ff01c0b620f13ab379517e7d6d6654748d194482",
          "active/One.lean": "44b9fe37bc5f0b2d93db6aed6cb7c8143841f1d21e63fd69aaf37d39e2a9c4cb"}
CASES = ["award", "erase", "queue", "unique", "combined"]
ARMS = {"explicit-file": "explicit", "one-invocation": "invoke"}
COMMON = ["tests.framework.KernelDeps", "tests.framework.AuditModules", "tests.framework.invoke.Check"]
c = w.c


def reader():
    # choice/probe.py also exists. Resolve the public audit's sibling by exact path.
    path = sys.path[:]
    previous = sys.modules.get("probe")
    try:
        for name in ("probe", "audit"):
            spec = importlib.util.spec_from_file_location("_invoke_" + name, w.ROOT / AUDIT / (name + ".py"))
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            if name == "probe":
                sys.modules[name] = module
        module.activate()
        return module
    finally:
        sys.path[:] = path
        if previous is None:
            sys.modules.pop("probe", None)
        else:
            sys.modules["probe"] = previous


a = reader()


def group(slots):
    """Base comparison only. Paired trials require independent scheduling."""
    same([[s["row"], s["protocol"], s["case"], s["arm"], s["trial"], s["output"], s["lane"]]
          for s in slots], [["invoke", "compare", j, arm, 1, "first", "serial"]
                            for j in CASES for arm in ARMS], "invoke base group")
    matrix = coverage.policies()[1]
    row, = [r for r in matrix["rows"] if r["id"] == "invoke"]
    same(slots, list(coverage.slots(dict(matrix, rows=[row]), [])), "frozen invocation slots")
    return ["slot/" + s["slot"] for s in slots]


def routes(slots, job, actual):
    """After coverage.check, constrain the base owner and isolate any promoted jobs."""
    base = group(slots[:10])
    same(job["keys"], base, "base owner")
    wave = actual[base[0]]["wave"]
    for i, k in enumerate(base):
        row = actual[k]
        same([row[n] for n in ("kind", "wave", "ordinal", "output", "command")],
             ["driver", wave, i, job["output"], key(job)], "invocation route")
    if len(slots) > 10:
        matrix = coverage.policies()[1]
        spec, = [r for r in matrix["rows"] if r["id"] == "invoke"]
        same(slots, list(coverage.slots(dict(matrix, rows=[spec]), ["invoke"])), "promoted series")
        for s in slots[10:]:
            row = actual["slot/" + s["slot"]]
            need(s["lane"] == "serial" and row["ordinal"] == 0 and wave < row["wave"],
                 "promoted invocations must remain independent and serial")
            wave = row["wave"]


def modules(case):
    support, workers = a.JOBS[case]
    return COMMON + [a.PREFIX + n for n in [*support, *workers, "Audit" + workers[0]]]


def inputs():
    expected = c.read(w.ROOT / SOURCE / "expected.json")
    files = {SELF, w.SELF, w.AUDIT / "check.py", Path("scripts/framework_measure.py"),
             Path("scripts/framework_surface.py"), *(SOURCE / f for f in FROZEN),
             *(AUDIT / f for f in ["audit.py", "probe.py", "tests.py", "Probe.lean", "RegistrationProbe.lean"]),
             *(Path(m.replace(".", "/") + ".lean") for j in CASES for m in modules(j))}
    flat = [Path("tests/framework") / sub for sub in ("", "clients", "edits")] + [BASE / "pair"]
    for mod in sorted(a.INSTALL_AB - a.NATIVE):
        candidates = ([Path(a.DERIVED[mod])] if mod in a.DERIVED else
                      [p / (mod + ".lean") for p in flat if (w.ROOT / p / (mod + ".lean")).is_file()])
        need(len(candidates) == 1, "unresolved combined source " + mod)
        files.add(candidates[0])
    translations = BASE / "applications/costs/translations.json"
    files.add(translations)
    pair = [u for u in c.read(w.ROOT / translations)["units"] if u[0].startswith("pair/")]
    same(sorted(Path(u[0]).stem for u in pair), sorted(a.INSTALL_AB & a.NATIVE), "pair native inventory")
    files.update(Path(p) for u in pair for p in u[2])
    for case in expected["cases"]:
        files.update(Path(case[k]) for k in ("source", "header") if k in case)
    files.update([BASE / "b1_order.py", BASE / "b1_coverage.py", Path("lean-toolchain")])
    return sorted(files)


def frozen(src):
    need(w.ROOT == Path.cwd() == a.ROOT and Path(__file__).absolute() == w.ROOT / SELF
         and a.HERE == w.ROOT / AUDIT and sys.modules["framework_measure"].ROOT == w.ROOT,
         "wrong invocation reader or source")
    same([list(a.JOBS), list(a.ARMS), a.PROFILE], [CASES, ["invoke", "explicit"], FROZEN["expected.json"]],
         "audit policy")
    for f, pin in FROZEN.items():
        same(digest(w.ROOT / SOURCE / f), pin, "frozen " + f)
    for path in inputs():
        same(digest(w.ROOT / path), src["files"][str(path)]["sha256"], "invocation input " + str(path))


def steps(folder, prepared):
    """Bind the offline proof commands and the three independent evidence stages."""
    env, jobs = w.environment(), folder / "jobs"
    rows = []
    for case in CASES:
        overrides = {"LEAN_PATH": os.pathsep.join(prepared[case]["roots"])} if case in prepared else {}
        rows.append(dict(name=case, env=dict(env, **overrides), argv=[
            "lake", "env", "lean", "-j1", "--run", str(SOURCE / "active/One.lean"), case, str(jobs / case)]))
    records = str(folder / "records")
    for name, args in [("probe", [records, *(str(jobs / j) for j in CASES)]),
                       ("audit", [records, "--report", str(folder / "surface.json")]), ("tests", [records])]:
        rows.append(dict(name=name, argv=[sys.executable, "-B", str(AUDIT / (name + ".py")), "--scope", *args], env=env))
    return rows


def bind(root, src, slots, prepared, fresh=False):
    keys = group(slots)
    frozen(src)
    need(root.is_absolute() and root.resolve() == root and not root.is_relative_to(w.ROOT)
         and not set(":\r\n\\").intersection(str(root)), "external invocation output")
    coverage.fields(prepared, "erase combined")
    output = "invoke-" + key([keys, prepared])
    folder = root / output
    need(not fresh or not os.path.lexists(folder), "reused invocation directory")
    for overlay in prepared.values():
        coverage.fields(overlay, "at roots")
        paths = overlay["roots"]
        need(type(overlay["at"]) is int and 0 <= overlay["at"] <= 5
             and isinstance(paths, list) and paths and len(set(paths)) == len(paths), "overlay order")
        for p in paths:
            need(Path(p).is_absolute() and str(Path(p).resolve()) == p and not set(":\r\n\\").intersection(p)
                 and not Path(p).is_relative_to(folder) and not folder.is_relative_to(Path(p)), "overlay root")
    support = [Path(p) for row in prepared.values() for p in row["roots"]]
    need(all(not left.is_relative_to(right) for i,left in enumerate(support)
             for j,right in enumerate(support) if i != j), "overlapping preparations")
    primary = steps(folder, prepared)[0]
    obligations = [dict(policy=key(s), lane=s["lane"], revision=src["commit"]) for s in slots]
    return dict(keys=keys, lane="serial", condition=None, revision=src["commit"], policy=key(obligations),
                output=output, argv=primary["argv"], env=primary["env"])


def approved(release, snapshot, plan, review, pin, root, prepared):
    """Rebind all original comparison keys even when a separate decision was requested."""
    report = coverage.check(release, snapshot, plan, review, pin)
    lock = coverage.read(review, pin)
    src = coverage.read(snapshot, lock["snapshot"])["source"]
    _, matrix, panel = coverage.policies()
    inventory, _ = coverage.inventory(matrix, panel, lock["decisions"])
    slots = [s for s in inventory.values() if s["row"] == "invoke"]
    job = bind(root, src, slots[:10], prepared)
    routes(slots, job, dict(report["final"]))
    return src, slots[:10], job


def paths(prepared):
    base = list(map(str, c.search_roots(c.default_prefix())))
    same(len(base), 5, "pinned Lake path count")
    for path in base:
        need(not os.path.lexists(Path(path) / SOURCE), "preinstalled worker")
    result = {j: base.copy() for j in CASES}
    for case, overlay in prepared.items():
        i, extra = overlay["at"], overlay["roots"]
        for p in extra:
            c.canonical(p)
            need(p not in base and not os.path.lexists(Path(p) / SOURCE), "shadowing overlay")
        result[case][i:i] = extra
        expected = ["EraseInput"] if case == "erase" else sorted(a.INSTALL_AB)
        for module in expected:
            leaf = module + ".olean"
            hits = [p for p in result[case] if os.path.lexists(Path(p) / leaf)]
            need(len(hits) == 1 and hits[0] in extra, "missing or shadowed " + module)
        if case == "combined":
            objects = sorted(str(p.relative_to(root)) for root in map(Path, extra) for p in root.rglob("*.olean"))
            same(objects, sorted(m+".olean" for m in expected), "unexpected combined support")
    return result


def rows(folder, prepared, lo, hi, records):
    """Validate the actual scheduler intervals and streams, including the shared probes."""
    need(type(lo) is type(hi) is int and 0 < lo < hi and isinstance(records, list), "invocation interval")
    required = steps(folder, prepared)
    same(len(records), len(required), "invocation stage count")
    previous = lo
    for spec, row in zip(required, records, strict=True):
        name = spec["name"]
        left, right = row["startNs"], row["endNs"]
        need(type(left) is type(right) is int and previous <= left < right <= hi, "interval " + name)
        err = folder / (name + ".stderr")
        same(row, dict(**spec, startNs=left, endNs=right, exit=0, stderr=digest(err),
                       stdout=digest(folder / (name + ".stdout"))), "supervisor " + name)
        need(not err.stat().st_size, "diagnostics " + name)
        previous = right


def seal(folder, job, review, prepared, lo, hi, records):
    """Supervisor fields for a complete run. Use observed clocks, statuses and stream hashes."""
    need(re.fullmatch("[a-f0-9]{64}", review), "invocation review")
    rows(folder, prepared, lo, hi, records)
    return dict(schema=SCHEMA, review=review, command=key(job), cwd=str(w.ROOT), startNs=lo, endNs=hi,
                exit=0, steps=records, frozen=FROZEN, surface=digest(folder / "surface.json"),
                artifacts={n: w.snapshot(folder / n) for n in ("jobs", "records")},
                overlays=overlays(prepared))


def overlays(prepared):
    return {p: w.snapshot(Path(p)) for group in prepared.values() for p in group["roots"]}


def produce(root, src, slots, job, prepared, review_pin, pins, invoke, clock=time.monotonic_ns):
    """The supervisor authenticates approved(), preparation pins and the runner.
    Supply invoke(descriptor, stdout, stderr) returning the numeric exit code.
    """
    same(job, bind(root, src, slots, prepared, True), "approved invocation group")
    need(re.fullmatch("[0-9a-f]{64}", review_pin), "review pin")
    paths(prepared)
    same(overlays(prepared), pins, "preparation inputs")
    folder = root / job["output"]
    folder.mkdir(mode=0o700)
    (folder / "jobs").mkdir()
    start = clock()
    records = []
    for step in steps(folder, prepared):
        name = step["name"]
        out, err = [folder / (name + suffix) for suffix in (".stdout", ".stderr")]
        lo = clock()
        try:
            with out.open("xb") as stdout, err.open("xb") as stderr:
                status = invoke(dict(step, cwd=str(w.ROOT)), stdout, stderr)
        except Exception as exc:
            w.write(folder / "failed.json", dict(command=key(job), steps=records, pending=step,
                    error=type(exc).__name__, startNs=lo, endNs=clock()))
            raise
        records.append(dict(step, startNs=lo, endNs=clock(), exit=status, stdout=digest(out), stderr=digest(err)))
        if type(status) is not int or status or err.stat().st_size:
            w.write(folder / "failed.json", dict(command=key(job), steps=records))
            raise ValueError("failed invocation child " + name)
    end = clock()
    data = seal(folder, job, review_pin, prepared, start, end, records)
    same(data["overlays"], pins, "changed preparations")
    path = folder / "receipt.json"
    w.write(path, data)
    return dict(command=key(job), startNs=start, endNs=end, exit=0, sha256=digest(path))


def role(job, mod):
    if mod == "replay":
        return "replay"
    if mod in COMMON:
        return "harness"
    name = mod.removeprefix(a.PREFIX)
    if name in a.JOBS[job][0]:
        return "support"
    if name in a.JOBS[job][1]:
        return "installer" if name.startswith("Install") else "worker"
    return "audit"


def check_object(path):
    with c.regular(path).open("rb") as f:
        header = f.read(16)
    need(header.startswith(b"olean\x04\x014.37.1\0"), "object " + str(path))


def worker(case, job, arm, search):
    """Read every local command, including helpers, installation, audit and replay."""
    path = job / arm
    files, costs, messages = [], [], []
    targets = modules(case)
    for mod in [*targets, "replay"]:
        part = role(case, mod)
        if mod == "replay":
            cmd, args = "leanchecker", ["-v", *targets]
        else:
            stem = mod.replace(".", "/")
            src, obj = stem + ".lean", stem + ".olean"
            files.extend([src, obj])
            check_object(path / obj)
            if arm != "explicit" or part not in ("worker", "installer"):
                same(digest(path / src), digest(w.ROOT / src), "copied source " + mod)
            cmd, args = "lean", ["-j1", "-R", str(path), "-o", str(path / obj), str(path / src)]
        files.extend(mod + suffix for suffix in (".json", ".stderr", ".log"))
        status = c.read(path / (mod + ".json"))
        ms = status["elapsedMs"]
        need(type(ms) is int and ms >= 0, "child clock " + mod)
        export = int(arm == "invoke" and part in ("worker", "installer"))
        env = [["LEAN_NUM_THREADS", "1"], ["LEAN_PATH", os.pathsep.join([str(path), *search])],
               ["THESEUS_INVOKE_EXPORT", str(export)]]
        same(status, dict(cmd=cmd, args=args, env=env, exit=0, elapsedMs=ms), "inner invocation " + mod)
        lines = c.regular(path / (mod + ".log")).read_text().splitlines()
        need(not c.regular(path / (mod + ".stderr")).stat().st_size and
             all("declaration uses `sorry`" not in line for line in lines), "failed child " + mod)
        if mod == "replay":
            same(sorted(lines), sorted("replaying " + n for n in targets), "replay acknowledgements")
        elif part == "audit":
            expected = [a.root(case) + n for name in a.JOBS[case][1] for n in a.parts(case, name) if n != "selected"]
            same(sorted(lines), sorted("matched " + n for n in expected), "typed endpoints")
        elif part in ("worker", "installer"):
            reports = [c.parse(line, mod) for line in lines]
            if arm == "explicit":
                same(reports, [a.PROVIDERS[case]] if part == "installer" else [], "explicit worker output")
        else:
            same(lines, [], "unclean helper log")
        costs.append(dict(module=mod, role=part, ms=ms))
        messages.append(f"{mod} {ms} ms, exit 0")
    c.exact(path, files)
    return costs, messages


def paired(folder, case, search, elapsed):
    job = folder / "jobs" / case
    same(sorted(p.name for p in job.iterdir()), ["checked.json", "explicit", "invoke"], "pair inventory")
    costs, stdout = {}, []
    for arm in a.ARMS:
        costs[arm], messages = worker(case, job, arm, search)
        stdout.extend(messages)
    expected = dict(schema="theseus.invoke-checked/1", id=case, proof="checked", residuals=0,
                    replay=["invoke/replay.json", "explicit/replay.json"])
    same(c.read(job / "checked.json"), expected, "launcher success")
    lines = (folder / (case + ".stdout")).read_text().splitlines()
    same(lines[:-1], stdout, "execution order")
    same(c.parse(lines[-1], case), expected, "launcher output")
    durations = [s["ms"] for arm in costs.values() for s in arm]
    need(sum(durations) <= elapsed // 10**6 + 1, "children exceed outer process")
    return costs


def graphs(folder, ns):
    """Constrain every path before handing the records to the public surface auditor."""
    data = folder / "records"
    jobs = {j: str(folder / "jobs" / j) for j in CASES}
    same(c.read(data / "jobs.json"), jobs, "probe targets")
    labels = [arm + "-" + worker for j in CASES for arm in a.ARMS for worker in a.JOBS[j][1]]
    labels.extend(["fixture", "control"])
    c.exact(data, ["jobs.json", "RegistrationProbe.olean", *(n + suffix for n in labels
             for suffix in (".json", ".jsonl", ".stderr", ".lean"))])
    check_object(data / "RegistrationProbe.olean")
    duration, output = 0, []
    for n in labels:
        log = c.read(data / (n + ".json"))
        coverage.fields(log, "args cwd LEAN_PATH source elapsedNs exit compiler output")
        need(type(log["elapsedNs"]) is int and log["elapsedNs"] > 0, "probe duration")
        same(log["exit"], 0, "probe status")
        duration += log["elapsedNs"]
        count = 0
        with (data / (n + ".jsonl")).open(encoding="utf8") as stream:
            for line in stream:
                event = json.loads(line)
                need(isinstance(event, list) and event, "probe record")
                if event[0] == "module":
                    need(re.fullmatch(r"[\w']+(?:\.[\w']+)*", event[1]), "unsafe module path")
                count += 1
        output.append(f"{n} {count} records")
    same((folder / "probe.stdout").read_text().splitlines(), output, "probe inventory")
    need(duration <= ns, "probe intervals")
    # Pure reader. Rechecks the type/value graphs, aliases, registration order,
    # exact expansions and provider arguments. No subprocess in audit.audit.
    report = a.audit(data)
    same(c.read(folder / "surface.json"), report, "reconstructed surface")
    same((folder / "audit.stdout").read_text(),
         "Audited five invocation pairs, 47 roles per arm, 16 import graphs and the opaque control\n",
         "surface confirmation")
    same((folder / "tests.stdout").read_text().splitlines(),
         ["rejected " + " -> ".join(report["opaqueControl"]["path"]),
          "rejected shadowed worker payload", "rejected changed active labels", "rejected dispatch precedence",
          "rejected application barrier", "rejected unexpected handwritten or missing declaration",
          "rejected InvokeCases.Unique.caller uses forbidden input", "rejected changed type or value dependencies",
          "rejected InvokeCases.CombinedAB.caller uses forbidden input", "rejected provider in open imports"],
         "independent graph controls")
    return report


def summarize(slots, report, costs, spans):
    same(report["roles"], {"explicit": 47, "invoke": 47}, "role counts")
    same(list(report["cases"]), CASES, "case order")
    matrix, physical = [], []
    for s in slots:
        case, arm = s["case"], ARMS[s["arm"]]
        body = report["cases"][case]
        profile = body["profile"]
        _, level, fuel, normal, selection, program, header = a.CASES[case]
        same([profile[k] for k in ("name", "class", "key", "answer")], [case, level, selection, normal],
             "role profile " + case)
        names, exports = [], {}
        for worker_name in a.JOBS[case][1]:
            parts = a.parts(case, worker_name)
            evidence = body["arms"][arm + "-" + worker_name]
            expected = [a.root(case) + n for n in parts]
            same(sorted(evidence["claims"]), sorted(expected), "arm roles " + worker_name)
            names.extend(expected)
            info = body["workers"][worker_name]
            exports[worker_name] = dict(dependencyDigest=info["dependencyDigest"],
                                        invocationLine=info["line"], declarations=key(info["declarationSource"]),
                                        providers=info["providers"])
        matrix.append(dict(key="slot/" + s["slot"], case=case, arm=s["arm"], worker=arm,
                           matrixInput=s["input"], profileInput=level, qualification=None,
                           support=a.JOBS[case][0], program=program, header=header, normal=normal,
                           roleNames=names, exports=exports, witnessFuel=fuel, residuals=0))
    for case in CASES:
        for arm in a.ARMS:
            stages = costs[case][arm]
            totals = Counter()
            for row in stages:
                totals[row["role"]] += row["ms"]
            physical.append(dict(case=case, worker=arm, stages=stages,
                                 msByRole=dict(totals), totalMs=sum(totals.values())))
    return dict(rows=matrix, workerOrder=physical, outerNs=spans)


def check(root, src, slots, job, prepared, review_pin, before, pins):
    """Require an already authenticated, single-owner supervisor receipt."""
    same(job, bind(root, src, slots, prepared), "reviewed invoke job")
    folder = root / job["output"]
    receipt = folder / "receipt.json"
    data = coverage.read(receipt, before["sha256"])
    same(data["overlays"], pins, "authorized preparations")
    need(receipt.stat().st_nlink == 1, "aliased invocation receipt")
    lo, hi = before["startNs"], before["endNs"]
    same(before, dict(command=key(job), startNs=lo, endNs=hi, exit=0, sha256=digest(receipt)), "observation")
    expected = ["jobs", "records", "surface.json", "receipt.json",
                *(r["name"] + suffix for r in steps(folder, prepared) for suffix in [".stdout", ".stderr"])]
    same(sorted(p.name for p in folder.iterdir()), sorted(expected), "controller files")
    same(sorted(p.name for p in (folder / "jobs").iterdir()), sorted(CASES), "launcher inventory")
    same(data, seal(folder, job, review_pin, prepared, lo, hi, data["steps"]), "invoke receipt")
    spans = {r["name"]: r["endNs"] - r["startNs"] for r in data["steps"]}
    searches = paths(prepared)
    costs = {j: paired(folder, j, searches[j], spans[j]) for j in CASES}
    report = graphs(folder, spans["probe"])
    summary = summarize(slots, report, costs, spans)
    same(digest(receipt), before["sha256"], "receipt during check")
    return dict(schema=SCHEMA, status="checked-observations", review=review_pin, command=key(job),
                observation=before["sha256"], revision=src["commit"], acceptance=False, newBodyCredits=0,
                approvedProfile=FROZEN["expected.json"], surface=data["surface"], **summary)
