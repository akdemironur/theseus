"""Bind the A5 batch and independent pilot reader. No subprocess launches here."""
from collections import Counter
import os
from pathlib import Path
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_coverage as cov
from b1_coverage import key, need
from development import workflow as w
from development.workflow import digest, same

sys.path.insert(0, str(w.ROOT))
from verification.continuation import schedule

BASE = Path("verification/deterministic")
SELF = BASE / "b1_overlap.py"
PILOT = BASE / "pilot"
CONT = Path("verification/continuation")
SCHEMA = "theseus.b1-overlap/1"
ARMS = ["serial", "one", "two", "four", "six"]
SLOTS = [1, 2, 4, 6]
PAIR = ["scalar.000-reference", "scalar.001-branch"]
POINT = "20261218:0"
FAMILIES = "reference branch framed loop guard reverse queue dynamic unique list search ring refarray mini history fifo".split()
GROUPS = dict(launch="guard queue dynamic list ring mini", scalar="reference branch framed loop",
              guard="guard", reverse="reverse", selected="queue ring unique list history mini dynamic refarray",
              search="search", fifo="fifo")
PAYMENT = ["Theseus.Applications." + m for m in "Credit Owner Remit RemitLink RemitWitness RemitExact".split()]
TESTS = {"test_framework_replay_parts.Parts": "conflicting_names_and_reordered_launch shared_provider singleton "
         "mutations reject_changed_checker_before_loading interrupted_attempt_is_never_complete",
         "__main__.Windows": "nested_bounds independent_jobs receipt resource_stop"}
CHECK = "a5-check"
RUN = "overlap"
COUNT = 23
MODULES = 137
FREE = 4 * 2**30


def inputs():
    return [SELF, BASE/"b1_coverage.py", BASE/"b1_order.py", w.SELF, w.AUDIT/"check.py",
             Path("verification/draws.tsv"), Path("lean-toolchain"),
             *(PILOT / (n + ".py") for n in ("fixtures", "run", "test", "observe", "stages")),
             *(CONT / (n + ".py") for n in ("test_schedule", "test_framework_replay_parts", "schedule",
                                            "benchmark", "dispatch", "checkpoints", "replay_jobs"))]


def sources(src):
    need(Path.cwd() == w.ROOT and Path(__file__).absolute() == w.ROOT / SELF and
         Path(schedule.__file__).resolve() == w.ROOT / CONT / "schedule.py", "trusted overlap reader")
    for p in inputs():
        same(digest(w.ROOT / p), src["files"][str(p)]["sha256"], "overlap reader " + str(p))


def environment():
    home = str(Path.home())
    return dict(PATH=f"{home}/.elan/bin:{home}/.cargo/bin:/usr/local/bin:/usr/bin:/bin", HOME=home,
                LANG="C.UTF-8", LC_ALL="C.UTF-8", TZ="UTC", PYTHONDONTWRITEBYTECODE="1",
                CARGO_NET_OFFLINE="true", LEAN_NUM_THREADS="1", GIT_CONFIG_NOSYSTEM="1",
                GIT_CONFIG_GLOBAL=os.devnull, GIT_NO_REPLACE_OBJECTS="1", GIT_TERMINAL_PROMPT="0")


def steps(root, index):
    need(type(index) is int and index in (0, 1), "overlap step")
    folder = root / RUN
    trial, fixtures = folder / "trial", folder / "fixtures"
    python = [sys.executable, "-I", "-B"]
    script = [*python, str(PILOT / "run.py")]
    def row(name, argv):
        return dict(name=name, argv=argv, env=environment(), cwd=str(w.ROOT))
    def pilot(action):
        return row(action, [*script, action, str(trial), "--generated", str(fixtures)])
    if index:
        return [pilot("check")]
    return [row("controls", [*python, "-W", "error", str(PILOT / "test.py"), "-v"]),
            row("generate", [*script, "generate", str(fixtures)]), pilot("run")]


def jobs(root, src, fresh=False):
    need(root.is_absolute() and root.resolve() == root and not root.is_relative_to(w.ROOT)
         and not set(":\n\r\\").intersection(str(root)), "external root")
    sources(src)
    matrix = cov.policies()[1]
    row, = [r for r in matrix["rows"] if r["id"] == RUN]
    slots = list(cov.slots(dict(matrix, rows=[row]), []))
    same([[s["arm"], s["case"], s["trial"], s["protocol"], s["lane"]] for s in slots],
         [[arm, "a5", 1, "batch", "A5"] for arm in ARMS], "pilot matrix")
    commit = src["commit"]
    def job(index, out, keys, lane, specs):
        need(not fresh or not os.path.lexists(root / out), "existing pilot output")
        cmd = steps(root, index)[-1]
        policies = [dict(policy=key(spec), lane=lane, revision=commit) for spec in specs]
        return dict(keys=keys, lane=lane, revision=commit, condition=None, policy=key(policies),
                    argv=cmd["argv"], env=cmd["env"], output=out)
    return [job(0, RUN, ["slot/" + s["slot"] for s in slots], "A5", slots),
            job(1, CHECK, [CHECK], "serial", [[CHECK, key(matrix), commit]])]


def approved(release, snapshot, plan, review, pin, root):
    routes = dict(cov.check(release, snapshot, plan, review, pin)["final"])
    lock = cov.read(review, pin)
    src = cov.read(snapshot, lock["snapshot"])["source"]
    cmds = jobs(root, src)
    last = 0
    for cmd in cmds:
        wave = routes[cmd["keys"][0]]["wave"]
        need(wave > last, "overlap barrier")
        last = wave
        for i, name in enumerate(cmd["keys"]):
            route = routes[name]
            same([route[f] for f in ("kind", "command", "output", "wave", "ordinal")],
                 ["driver", key(cmd), cmd["output"], wave, i], "reviewed pilot command")
    return src, cmds


def reviewed(release, snapshot, plan, review, pin, root, before):
    """Use the ceiling from the authenticated plan, including any unused headroom."""
    src, commands = approved(release, snapshot, plan, review, pin, root)
    lock = cov.read(review, pin)
    return check(root, src, commands, pin, before, ceiling=lock["ceiling"])


def read(path):
    need(path.stat().st_nlink == 1, "aliased record")
    return cov.read(path, digest(path))


def controls(text):
    rows = text.strip().splitlines()
    expected = [f"test_{n} ({cls}.test_{n}) ... ok" for cls, names in TESTS.items() for n in names.split()]
    # unittest includes its elapsed time on stderr.
    same(sorted(rows[:len(expected)]), sorted(expected), "pilot controls")
    need(len(rows) == len(expected)+5 and rows[-5] == rows[-2] == "" and rows[-4] == "-"*70
         and re.fullmatch(r"Ran 10 tests in [0-9]+(?:\.[0-9]+)?s", rows[-3]) and rows[-1] == "OK",
         "complete control run")


def identity(folder, src, ctx):
    plan = ctx["plan"]
    same([ctx["root"], ctx["out"], ctx["revision"], ctx["fixture"]["receipt"]],
         [str(folder/"fixtures"), str(folder/"trial"), src["commit"], key(read(folder/"fixtures/generation.json"))],
         "current generated pilot")
    same([plan[k] for k in ("schema", "point", "cases", "pair", "slots", "threads", "stage_seconds",
         "case_seconds", "fresh_seconds", "reserve_mib", "minimum_free_bytes")],
         ["theseus-replay-pilot-1", POINT, dict(launch=GROUPS["launch"].split(), framework=FAMILIES,
          combined=["payment"]), PAIR, SLOTS, 1, 240, 540, 1800, 3072, FREE], "pilot scope")
    required = {str(PILOT / (f + ".py")) for f in ("run", "fixtures", "stages", "observe", "test")}
    need(required <= set(ctx["infrastructure"]), "missing pilot implementation")
    for f, pin in ctx["infrastructure"].items():
        need(f in src["files"], "unreviewed pilot code")
        same([src["files"][f]["sha256"], digest(w.ROOT / f)], [pin, pin], "pilot input " + f)


def reference(out, summary):
    """Recover all 22 generated identities plus payment from the unfiltered reference."""
    names = {}
    for label, families in GROUPS.items():
        doc = read(out / "reference" / label / "summary.json")
        rows = doc["rows"]
        n = len(families.split())
        same([doc["complete"], doc["failures"], doc["planned"], doc["passed"], doc["selected"], len(rows)],
             [True, [], n, n, n, n], "full serial reference " + label)
        same(sorted(r["family"] for r in rows), sorted(families.split()), "family inventory " + label)
        for i, row in enumerate(rows):
            family, leaf = row["family"], row["directory"]
            need(leaf in (f"{i:03d}", f"{i:03d}-{family}") and row["point"] == POINT and
                 row["status"] == "pass", "serial case")
            mods = row["modules"]
            same(row["stages"][1]["command"], ["leanchecker", "-v", *mods], "serial kernel scope")
            names[label+"."+leaf] = mods
    payment = read(out / "reference/payment/commands.json")
    same(payment[1]["command"], ["leanchecker", "-v", *PAYMENT], "combined kernel scope")
    names["combined.payment"] = PAYMENT
    idx = summary["stages"]["index"]
    same([len(names), sum(map(len, names.values())), summary["cases"], summary["modules"],
          idx["commands"], idx["arguments"], sorted(idx["commands_by_case"])],
         [COUNT, MODULES, COUNT, MODULES, 2*COUNT, 2*MODULES, sorted(names)], "pilot totals")
    need(set(PAIR) <= set(names), "missing scalar fallback")
    same(summary["recovery"]["history"], dict(begin=5, interrupted=1, ok=4, invalidate=1, pool=2),
         "disposable recovery")
    same([summary["aggregate"]["passed"], summary["aggregate"]["report"]],
         [COUNT-1, digest(out/"fresh/checked/summary.json")], "representative fresh aggregate")
    return names


def degraded(sample):
    schedule.sample(sample["memory"])
    return sample["free"] < FREE or sample["io"]["full"]["avg10"] >= 5 or \
        sample["io"]["some"]["avg10"] >= 10 or schedule.pressure(sample["memory"], sample["memory"], 3072*1024)


def stop_reason(before, after, stats, previous, rate):
    if degraded(before) or degraded(after) or stats["throttled"]:
        return "resource pressure"
    if schedule.pressure(before["memory"], after["memory"], 3072*1024):
        return "memory or swap pressure"
    if stats["reports"] != 1 or stats["attempts"] != {"ok": COUNT}:
        return "interrupted or retried trial"
    if previous and rate < previous:
        return "throughput declined"
    if previous and stats["max_running"] < 2:
        return "no parallel admission"


def witness(out, tag, arm, names, prefix):
    """Bind reported windows to both real child logs and private requests."""
    proof = arm["overlap"]
    if proof is None:
        return
    a, b = proof["first"], proof["second"]
    need(len({a["pid"], b["pid"], a["worker"], b["worker"]}) == 4 and
         all(a[k] != b[k] for k in ("job", "output", "identity", "log")) and
         a["batch"] == b["batch"], "shared job or worker")
    start, end = arm["before"]["monotonic_ns"], arm["after"]["monotonic_ns"]
    for event in (a, b):
        name = event["job"]
        need(name in names, "wrong witness task")
        folder = Path(event["output"])
        need(folder.parent == out/tag/"jobs" and re.fullmatch(re.escape(name)+r"\.[0-9]{4}", folder.name)
             and folder.resolve() == folder, "witness path")
        recipe = read(folder/"request.json")
        children = read(folder/"children.json")
        same([len(children), children[1], digest(folder/"request.json")],
             [2, {k:v for k,v in event.items() if k not in ("job", "batch", "identity", "output")},
              event["identity"]], "raw kernel")
        same([recipe["stdout"], recipe["env"]["TMPDIR"], recipe["env"]["EPHYRA_REGRESSIONS_DIR"],
              recipe["argv"][-2], recipe["seconds"]],
             [str(folder/"worker.log"), str(folder/"tmp"), str(folder/"regressions"),
              str(folder/"result"), 540], "worker paths and limits")
        log = Path(event["log"])
        need(log.parent == folder/"result" and log.resolve() == log, "kernel log")
        same(Counter(log.read_text().splitlines()), Counter("replaying "+m for m in names[name]),
             "raw acknowledgements")
        same([event["threads"], event["exit"], event["group"], event["exe"], event["cmd"]],
             ["1", 0, event["worker"], str(prefix/"bin/leanchecker"), ["leanchecker", "-v", *names[name]]],
             "kernel endpoint")
        marks = [event[k] for k in ("start_ns", "exec_ns", "alive_ns", "end_ns")]
        need(all(type(x) is int and x > 0 for x in [*marks, event["pid"], event["worker"], event["polls"]])
             and start <= marks[0] < marks[1] < marks[2] < marks[3] <= end, "kernel window")
    ns = min(a["alive_ns"], b["alive_ns"]) - max(a["exec_ns"], b["exec_ns"])
    need(ns > 0 and type(proof["overlap_ns"]) is int and proof["overlap_ns"] == ns, "no real overlap")
    return proof


def decision(out, summary, names, prefix, lo, hi):
    trials = summary["trials"]
    chosen = previous = stop = overlap = None
    first = None
    stamps = []
    records = []
    last = lo
    actual = []
    def batch(tag, count, tasks):
        nonlocal last
        arm = trials[tag]
        pre, post = arm["before"], arm["after"]
        same([read(out / (p+"-"+tag+".json")) for p in ("before", "after")],
             [pre, post], "pressure samples")
        start, end = pre["monotonic_ns"], post["monotonic_ns"]
        stats = arm["stats"]
        need(type(start) is type(end) is int and last <= start < end <= hi and
             1 <= stats["max_running"] <= count and stats["reports"] > 0 and not stats["missing_reports"],
             "batch interval or coverage")
        need(pre["free"] >= FREE and (count == 1 or
             (not degraded(pre) and pre["memory"]["cpu_slots"] >= count)), "unavailable workers")
        same(sorted(j["job"] for j in arm["jobs"]), sorted(tasks), "complete batch")
        need(all(j["timeout_s"] == 540 and j["mib"] >= 3072 for j in arm["jobs"]), "job limits")
        if arm["overlap"] is not None:
            need(stats["max_running"] >= 2, "inconsistent worker count")
        actual.append(tag)
        stamps.extend([p + "-" + tag + ".json" for p in ("before", "after")])
        last = end
        return arm, witness(out, tag, arm, tasks, prefix)
    for size in SLOTS:
        tag = "workers-" + str(size)
        if stop:
            break
        if tag not in trials:
            pre = read(out / ("before-" + tag + ".json"))
            need(size > 1 and last <= pre["monotonic_ns"] <= hi and
                 (degraded(pre) or pre["memory"]["cpu_slots"] < size), "unexplained missing arm")
            stamps.append("before-" + tag + ".json")
            last, stop = pre["monotonic_ns"], "host limit"
            break
        arm, proof = batch(tag, size, names)
        duration = (arm["after"]["monotonic_ns"] - arm["before"]["monotonic_ns"])/1e9
        rate = COUNT/duration
        same([arm["elapsed_s"], arm["jobs_per_s"]], [duration, rate], "throughput")
        need(0 < arm["stats"]["reported_elapsed_s"] <= duration, "pool duration")
        stop = stop_reason(arm["before"], arm["after"], arm["stats"], previous, rate)
        if size == 1 or not stop:
            chosen = size
        if proof:
            need(size > 1, "single worker overlap")
            if overlap is None:
                first, overlap = tag, proof
        previous = rate
        records.append(dict(arm=tag, jobs=len(names), stats=arm["stats"], elapsed=duration,
                            rate=rate, journal=arm["journal"]))
    if overlap is None:
        small = {k:names[k] for k in PAIR}
        arm, overlap = batch("pair", 2, small)
        first = "pair"
    same(sorted(trials), sorted(actual), "exact trials")
    files = [p.name for p in out.iterdir()]
    same(sorted(p for p in files if p == "pair" or p.startswith("workers-")),
         sorted(actual), "unexpected replay folders")
    same(sorted(p for p in files if p.startswith(("before-", "after-"))), sorted(stamps),
         "unexpected pressure records")
    same([summary["stopped"], summary["selected"], summary["overlap"]], [stop, chosen, overlap], "decision")
    need(overlap is not None and chosen is not None, "no overlap")
    return dict(selected=chosen, stopped=stop, batches=records,
                unmeasured=SLOTS[len(records):], witness=overlap, witnessArm=first)


def evidence(root):
    """Pin the small reader inputs separately from the generation and private build seals.
    The upstream independent check reopens the generated fixture, engine and journals.
    """
    folder = root / RUN
    trial = folder / "trial"
    trees = {p.name:w.snapshot(p) for p in trial.iterdir() if p.is_dir() and
             (p.name in ("pair", "reference", "recovery", "stages", "fresh") or p.name.startswith("workers-"))}
    return dict(generation=digest(folder/"fixtures/generation.json"), trees=trees,
                data={p.name:digest(p) for p in trial.glob("*.json")})


def step_log(folder, spec, row, left, right):
    log = folder / "logs" / spec["name"]
    start, end = row["startNs"], row["endNs"]
    need(type(start) is type(end) is int and left <= start < end <= right, "stage clock")
    same(row, dict(**spec, startNs=start, endNs=end, exit=0,
                   stdout=digest(log/"stdout"), stderr=digest(log/"stderr")), "stage receipt")
    if spec["name"] == "controls":
        controls((log/"stderr").read_text())
    return end


def record(root, index, command, review, prior, lo, hi, rows):
    folder = root / command["output"]
    need(type(lo) is type(hi) is int and 0 < lo < hi, "outer interval")
    specs = steps(root, index)
    w.c.exact(folder/"logs", [s["name"]+"/"+f for s in specs for f in ("stdout", "stderr")])
    left = lo
    for spec, row in zip(specs, rows, strict=True):
        left = step_log(folder, spec, row, left, hi)
    return dict(schema=SCHEMA, review=review, command=key(command), previous=prior, startNs=lo, endNs=hi,
                exit=0, steps=rows, evidence=evidence(root))


def one(root, index, command, pin, prior, stamp):
    folder = root / command["output"]
    path = folder / "receipt.json"
    need(path.stat().st_nlink == 1, "aliased receipt")
    data = cov.read(path, stamp["sha256"])
    lo, hi = stamp["startNs"], stamp["endNs"]
    same(stamp, dict(command=key(command), startNs=lo, endNs=hi, sha256=digest(path), exit=0), "pilot stamp")
    same(data, record(root, index, command, pin, prior, lo, hi, data["steps"]), "pilot receipt")
    entries = ["logs", "receipt.json"] + ([] if index else ["fixtures", "trial"])
    same(sorted(p.name for p in folder.iterdir()), sorted(entries), "outer folder")
    return data


def produce(root, src, commands, review_pin, index, preceding, invoke, clock=time.monotonic_ns):
    """Only call after approved. The supervisor supplies a monitored invoke(spec, stdout, stderr)."""
    need(type(index) is int and index in (0, 1) and re.fullmatch("[0-9a-f]{64}", review_pin), "pilot job")
    same(commands, jobs(root, src), "approved pilot jobs")
    start = clock()
    command = commands[index]
    folder = root / command["output"]
    previous = None
    if index:
        first = one(root, 0, commands[0], review_pin, None, preceding)
        need(first["endNs"] <= start, "check before pilot")
        previous = preceding["sha256"]
    else:
        need(preceding is None and not os.path.lexists(root/CHECK), "unexpected pilot predecessor")
    folder.mkdir(mode=0o700)
    history, spec = [], None
    try:
        for spec in steps(root, index):
            log = folder / "logs" / spec["name"]
            log.mkdir(parents=True)
            out, err = log/"stdout", log/"stderr"
            left = clock()
            with out.open("xb") as stdout, err.open("xb") as stderr:
                status = invoke(spec, stdout, stderr)
            right = clock()
            history.append(dict(**spec, startNs=left, endNs=right, exit=status,
                                stdout=digest(out), stderr=digest(err)))
            step_log(folder, spec, history[-1], left, right)
        end = clock()
        data = record(root, index, command, review_pin, previous, start, end, history)
        if index:
            same(data["evidence"], first["evidence"], "changed pilot during independent check")
        path = folder / "receipt.json"
        w.write(path, data)
        return dict(command=key(command), startNs=start, endNs=end, exit=0, sha256=digest(path))
    except BaseException as exc:
        w.write(folder/"failed.json", dict(review=review_pin, command=key(command), previous=previous,
                startNs=start, endNs=clock(), steps=history, pending=spec, error=type(exc).__name__))
        raise


def check(root, src, commands, review_pin, before, ceiling=1):
    """Check authenticated rows. The caller must enforce this ceiling on subsequent work."""
    need(re.fullmatch("[0-9a-f]{64}", review_pin) and type(ceiling) is int and ceiling in SLOTS,
         "review or downstream ceiling")
    same(commands, jobs(root, src), "approved pilot jobs")
    run, verification = before
    first = one(root, 0, commands[0], review_pin, None, run)
    second = one(root, 1, commands[1], review_pin, run["sha256"], verification)
    need(first["endNs"] <= second["startNs"], "independent check chronology")
    same(first["evidence"], second["evidence"], "pilot drift")
    row = first["steps"][-1]
    folder = root / RUN
    out = folder / "trial"
    ctx, summary = read(out/"context.json"), read(out/"summary.json")
    identity(folder, src, ctx)
    same(summary["reference"], read(out/"serial.json"), "serial timing")
    names = reference(out, summary)
    result = decision(out, summary, names, Path(ctx["tools"]["prefix"]), row["startNs"], row["endNs"])
    need(ceiling <= result["selected"], "excess downstream ceiling")
    for j, action in enumerate(("run", "check")):
        log = root / commands[j]["output"] / "logs" / action / "stdout"
        lines = log.read_text().splitlines()
        need(lines and sum(line.startswith("Validated ") for line in lines) == 1, "pilot conclusion")
        same(lines[-1],
             f"Validated {COUNT} cases and {MODULES} modules, selected {result['selected']} workers, observed "
             f"{result['witness']['overlap_ns']} ns overlap", "pilot endpoint")
        same(digest(root / commands[j]["output"] / "receipt.json"), before[j]["sha256"], "changed receipt")
    arms = [dict(arm=arm, key=k, status="stopped" if i>len(result["batches"]) else "observed")
            for i,(arm,k) in enumerate(zip(ARMS,commands[0]["keys"],strict=True))]
    return dict(schema=SCHEMA, status="checked-observations", acceptance=False, newBodyCredits=0,
                review=review_pin, revision=src["commit"], cases=COUNT, modules=MODULES, arms=arms,
                serial=summary["reference"], resolver=ctx["resolver"]["stats"], ceiling=ceiling,
                receipts=[s["sha256"] for s in before], **result)
