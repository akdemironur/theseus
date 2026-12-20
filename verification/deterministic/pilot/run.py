"""Bounded development case replay. Run from the repository root with python3 -I -B."""
from argparse import ArgumentParser
from dataclasses import replace
import json
import math
import os
from pathlib import Path
import shutil
import sys
from time import monotonic_ns
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fixtures
from fixtures import A, HERE, ROOT
import benchmark
from checkpoints import Journal, publish
import dispatch
import framework_pool as pool
import framework_replay_parts as parts
import observe
import operations
import stages
import panel_inputs
import predecessor as p
import replay_jobs as jobs
import schedule

PAIR = ("scalar.000-reference", "scalar.001-branch")
SLOTS = (1, 2, 4, 6)
COUNT = 23
RESERVE = 3072
FREE = 4 * 2**30


def plan():
    families = [r["family"] for r in A.plan.manifest(ROOT)
                if r["kind"] == "draw" and r["seed"] == "20261218" and r["index"] == "0"]
    selections = {"launch":list(panel_inputs.FAMILIES), "framework":families, "combined":["payment"]}
    p.same(sum(map(len, selections.values())), COUNT, "pilot denominator")
    return dict(schema="theseus-replay-pilot-1", purpose="public development", point=fixtures.POINT,
                cases=selections, pair=list(PAIR), slots=list(SLOTS),
                barriers=["validated generation", "private build", "serial reference",
                          "workers in increasing batches", "recovery controls", "isolated fresh",
                          "stage probes", "independent check"],
                stage_seconds=240, case_seconds=540, threads=1, fresh_seconds=1800,
                reserve_mib=RESERVE, minimum_free_bytes=FREE,
                reservation_mib={k:jobs.replay_reservation(k) for k in [*families, "combined"]},
                policy="stop on throttling, IO pressure, timeout, disagreement or throughput decline")


def pressure(folder):
    psi = {}
    for line in Path("/proc/pressure/io").read_text().splitlines():
        name, *raw = line.split()
        values = dict(s.split("=") for s in raw)
        psi[name] = dict(avg10=float(values["avg10"]), total_us=int(values["total"]))
    return dict(monotonic_ns=monotonic_ns(), io=psi, free=shutil.disk_usage(folder).free,
                load=list(os.getloadavg()), memory=pool.memory())


def degraded(sample):
    schedule.sample(sample["memory"])
    return (sample["free"] < FREE or sample["io"]["full"]["avg10"] >= 5
            or sample["io"]["some"]["avg10"] >= 10 or
            schedule.pressure(sample["memory"], sample["memory"], RESERVE*1024))


def stopping(pre, post, stats, previous, rate):
    p.require(pre["monotonic_ns"] < post["monotonic_ns"], "unordered pressure sampling")
    if degraded(pre) or degraded(post) or stats["throttled"]:
        return "resource pressure"
    if schedule.pressure(pre["memory"], post["memory"], RESERVE*1024):
        return "memory or swap pressure"
    if stats["reports"] != 1 or stats["attempts"] != {"ok":COUNT}:
        return "interrupted or retried trial"
    if previous and rate < previous:
        return "throughput declined"
    if stats["max_running"] < 2 and previous:
        return "no parallel admission"


def sample(folder, name, writing):
    target = folder / (name+".json")
    if writing and not target.exists():
        publish(target, pressure(folder))
    return p.read(target)


def serial(src, folder, roots, path, env, writing):
    """Unfiltered CLI for every generated group, plus one combined application."""
    history = dict(path=str(folder), commands=[] if writing else p.read(folder/"commands.json"))
    step = A.Step(folder.parent, history, {}, not writing)
    step.src = src
    reader = parts.frozen(src)
    reports = {}
    for label, root in roots.items():
        dest = folder / label
        step.call(*A.plan.PY, A.plan.CHECKER, "cases", root, dest)
        reports[label] = reader.validated(dest)
        reference = parts.Reader(src, root, path)
        parts.contents(dest, reference.names)
        p.same(reports[label], reference.report(reports[label]["rows"], reports[label]["wall_s"]),
               "unfiltered group")
    both = folder / "payment"
    step.call("python3", "-I", "-B", observe.HERE, src, "payment", both, path, PATH=env["PATH"])
    p.same(len(history["commands"]), step.index, "reference commands")
    return reports, observe.combined(src, both, path)


def named(reports, combined):
    items = [(group+"."+row["directory"], row) for group, data in reports.items() for row in data["rows"]]
    items.append(("combined.payment", combined))
    p.same([len(items), len(dict(items))], [COUNT,COUNT], "unique case keys")
    return dict(items)


def requests(readers, src, path, base, expected):
    def command(root, name):
        return lambda out: ["python3", "-I", "-B", str(observe.HERE), str(root), name, str(out), path]

    tasks = []
    for label, reader in readers.items():
        for name in reader.names:
            t = jobs.case_task(reader, label, name, base)
            tasks.append(replace(t, command=command(reader.root, name)))
    identity = dict(context=base, selection=dict(family="combined", modules=observe.COMBINED))
    tasks.append(dispatch.Task("combined.payment", identity, src, command(src, "payment"),
                              lambda out:observe.combined(src, out, path), 540, jobs.replay_reservation("combined")))
    p.same([t.name for t in tasks], list(expected), "serial task list")
    # Size each initial job from the serial reference with headroom.
    # After an RSS stop only the released Task.for_attempt may raise it.
    def reserved(t):
        peak = max(s["peak_kib"] for s in expected[t.name]["stages"])
        return replace(t, mib=max(t.mib, math.ceil(1.25*peak/1024)+128))
    return sorted(map(reserved, tasks), key=jobs.replay_order)


def complete(journal, label, reader, path, results, reference):
    local = {name:results[label+"."+name] for name in reader.names}
    outputs = {name:t.path/"result" for name,(t,_) in local.items()}
    busy = dispatch.active_seconds([m for _,m in local.values()])
    certs = [journal.certificate(t.name) for t,_ in local.values()]

    def reconcile(folder, writing):
        fn = parts.merge if writing else parts.validate
        summary = fn(reader.r.ROOT, reader.root, outputs, folder/"checked", busy, path)
        p.same(benchmark.equivalent(summary), benchmark.equivalent(reference), "serial equivalence")
        return dict(cases=summary["passed"], modules=summary["module_count"],
                    report=p.digest(folder/"checked/summary.json"))

    return operations.single(journal, "merge-"+label, dict(jobs=certs), reconcile)[0]


def compare(ctx, folder, slots, lease, writing, *, pair=False):
    if writing:
        folder.mkdir(exist_ok=True)
    tasks = [t for t in ctx.tasks if not pair or t.name in PAIR]
    if pair:
        p.same([t.name for t in tasks], list(PAIR), "smaller overlap pair")
    prereqs = dict(context=ctx.base, slots=slots, pair=pair)
    j = Journal(folder, prereqs, A.Tree(), writing=writing)
    results = dispatch.dispatch(j, "replay", tasks, ctx.env, slots, lease, reserve_mib=RESERVE)
    events = []
    groups = {}
    if not pair:
        for label, reader in ctx.readers.items():
            groups[label] = complete(j, label, reader, ctx.path, results, ctx.reference[label])
    for task in tasks:
        name = task.name
        trial, data = results[name]
        p.same(data["workers"], slots, "fixed worker ceiling")
        row = (data["coverage"] if name == "combined.payment"
               else p.read(trial.path/"result/summary.json")["rows"][0])
        def normalize(case):
            return benchmark.equivalent(dict(wall_s=0, rows=[case]))
        p.same(normalize(row), normalize(ctx.expected[name]), "matched case")
        events.append(observe.checked(trial.path, row, ctx.path, ctx.prefix, data))
    j.check_complete()
    stats = schedule.validate(j)
    p.require(not stats["missing_reports"] and stats["reports"] > 0 and
              all(e["stats"]["workers"] == slots for e in j.scheduling), "incomplete trial")
    return groups, dict(journal=j.head, stats=stats, overlap=observe.overlap(events),
                        jobs=[dict(job=t.name, certificate=j.certificate(t.name),
                                   mib=t.for_attempt(j).mib, timeout_s=t.seconds) for t in tasks])


def trials(ctx, out, lease, writing):
    samples = {}
    selected, overlap, stop, previous = None, None, None, None
    for slots in SLOTS:
        tag = f"workers-{slots}"
        before = sample(out, "before-"+tag, writing)
        if slots > 1 and (degraded(before) or before["memory"]["cpu_slots"] < slots):
            stop = "host limit"
            break
        p.require(before["free"] >= FREE, "insufficient disk headroom")
        folder = out / tag
        groups, arm = compare(ctx, folder, slots, lease, writing)
        after = sample(out, "after-"+tag, writing)
        # Reopen every checkpoint and rebuild the complete reports before
        # admitting a higher worker count. Exclude readback from throughput.
        if writing:
            p.require(compare(ctx, folder, slots, lease, False) == (groups, arm), "arm readback")
        elapsed = (after["monotonic_ns"]-before["monotonic_ns"])/1e9
        stats = arm["stats"]
        p.require(elapsed >= stats["reported_elapsed_s"] > 0, "trial duration")
        rate = COUNT/elapsed
        samples[tag] = dict(**arm, before=before, after=after, elapsed_s=elapsed, jobs_per_s=rate)
        print(tag, stats["max_running"], "observed,", round(elapsed,3), "s", flush=True)
        stop = stopping(before, after, stats, previous, rate)
        overlap = overlap or arm["overlap"]
        if slots == 1 or not stop:
            selected = slots, groups
        if stop:
            break
        previous = rate
    if overlap is None:
        # A smaller public two-case fallback cannot change the full-panel choice.
        before = sample(out, "before-pair", writing)
        p.require(not degraded(before) and before["memory"]["cpu_slots"] >= 2,
                  "host cannot safely run the smaller pair")
        _, arm = compare(ctx, out/"pair", 2, lease, writing, pair=True)
        samples["pair"] = dict(**arm, before=before, after=sample(out, "after-pair", writing))
        overlap = arm["overlap"]
    p.require(overlap, "no independently verified kernel overlap")
    return selected[1], dict(trials=samples, selected=selected[0], stopped=stop, overlap=overlap)


def aggregate(src, path, groups, folder, writing):
    """Full submitted group coverage. Not the two 309-case acceptance aggregates."""
    history = dict(path=str(folder), commands=[] if writing else p.read(folder/"commands.json"))
    step = A.Step(folder.parent, history, {}, not writing)
    step.src = src
    out = folder / "checked"
    reports = [group / "checked" for group in groups.values()]
    step.call(*A.plan.PY, A.plan.CHECKER, "fresh", out, *reports)
    p.same(len(history["commands"]),1,"aggregate commands")
    proxy = SimpleNamespace(plan=SimpleNamespace(REPLAY=list(groups)))
    receipt = jobs.aggregate_receipt(proxy, src, "aggregate", {"replay-"+k:v for k,v in groups.items()},
                                     out, path)
    data = p.read(out / "summary.json")
    expected = []
    for report in reports:
        group = p.read(report / "summary.json")
        expected.append(dict(path=str(report), sha256=p.digest(report/"summary.json"), kind=group["kind"],
                             input=group["input"], count=group["passed"], modules=group["module_count"]))
    p.same([data["reports"], data["passed"], data["module_count"]],
           [expected, COUNT-1, sum(item["modules"] for item in expected)], "aggregate sources")
    return dict(**receipt, representative=data["representative"], passed=data["passed"])


def pilot(folder, out, lease, published, writing):
    provenance, done, groups, binding = fixtures.inputs(folder, published)
    roots = fixtures.panel(out, done, groups, writing)
    engine = out / "engine"
    if writing:
        engine.mkdir()
    system = jobs.identity(A, provenance/"current")
    receipt = jobs.prepare(A, provenance, engine, binding["state"], system, writing)
    src, path = engine/"current", receipt["lean_path"]
    prefix = Path(system["prefix"])
    env = dict(A.environment(), PATH=str(prefix/"bin")+os.pathsep+A.environment()["PATH"])
    revision = A.git(ROOT, "rev-parse", "HEAD") if writing else p.read(out/"context.json")["revision"]
    p.require(len(revision) == 40 and all(c in "0123456789abcdef" for c in revision), "revision format")
    A.git(ROOT, "merge-base", "--is-ancestor", revision, "HEAD")
    # Seal the live implementation including any uncommitted pilot patch.
    # A later unrelated commit is immaterial. A change to a reader is not.
    loaded = {Path(m.__file__).resolve() for m in list(sys.modules.values()) if getattr(m, "__file__", None)}
    code = set(HERE.glob("*.py")) | {f for f in loaded if f.is_relative_to(ROOT) and f.suffix == ".py"}
    evidence = dict(plan=plan(), fixture=binding, root=str(folder), out=str(out), tools=system,
                    environment=env, resolver=receipt, machine=A.identity(src),
                    infrastructure={str(f.relative_to(ROOT)):p.digest(f) for f in code},
                    revision=revision, panel=A.Tree().snapshot(out/"panel"))
    if writing:
        publish(out/"context.json", evidence)
    p.same(p.read(out/"context.json"), evidence, "pilot identity")
    print("Sealed generation, build, manifest and tools", flush=True)
    readers = {k:parts.Reader(src, v, path) for k,v in roots.items()}
    (reference, combined), timing = benchmark.timed(out,"serial",writing,
        lambda:serial(src, out/"reference", roots, path, env, writing))
    expected = named(reference,combined)
    base = p.key([evidence,A.Tree().snapshot(out/"reference"),timing])
    tasks = requests(readers, src, path, base, expected)
    ctx = SimpleNamespace(readers=readers, expected=expected, reference=reference,
                          tasks=tasks, path=path, prefix=prefix, env=env, base=base)
    groups, result = trials(ctx, out, lease, writing)
    recovery = benchmark.restart(A, done, src, path, roots["scalar"], base, out/"recovery", lease, writing)
    fresh = aggregate(src,path,groups,out/"fresh",writing)
    probes = stages.report(A, src, env, path, roots["scalar"], expected, out/"stages", writing)
    p.same(A.Tree().snapshot(src), binding["state"]["builds"][0], "engine drift")
    p.same(A.Tree().snapshot(out/"panel"), evidence["panel"], "paired input drift")
    summary = dict(inputs=base, reference=timing, **result, recovery=recovery, aggregate=fresh,
                   stages=probes, cases=len(expected), modules=sum(len(r["modules"]) for r in expected.values()))
    if writing:
        publish(out/"summary.json", summary)
    p.same(p.read(out/"summary.json"), summary, "pilot evidence")
    print("Validated", summary["cases"], "cases and", summary["modules"], "modules, selected",
          result["selected"], "workers, observed", result["overlap"]["overlap_ns"], "ns overlap", flush=True)


def main():
    p.require(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd()==ROOT,
              "use python3 -I -B from repository root")
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("plan", "generate", "run", "check"))
    cli.add_argument("out", type=p.canonical, nargs="?")
    choice = cli.add_mutually_exclusive_group()
    choice.add_argument("--development",type=p.canonical)
    choice.add_argument("--generated",type=p.canonical)
    args = cli.parse_args()
    if args.action == "plan":
        print(json.dumps(dict(plan=plan(), host=pressure(ROOT)), indent=2))
        return
    inputs = args.development or args.generated
    if not args.out or (args.action == "generate") != (inputs is None):
        cli.error("generate OUT, or run/check OUT with --development DIR or --generated DIR")
    for root in [ROOT] + ([inputs] if inputs else []):
        p.require(not root.is_relative_to(args.out) and not args.out.is_relative_to(root), "external output")
    writing = args.action != "check"
    if writing:
        p.require(shutil.disk_usage(args.out.parent).free >= FREE+4*2**30, "preparation space")
        args.out.mkdir()
    with p.lock(args.out/"lock", create=writing) as lease:
        if writing:
            p.supervise()
        if inputs:
            pilot(inputs, args.out, lease, bool(args.development), writing)
        else:
            fixtures.generate(args.out, True)


if __name__ == "__main__":
    main()
