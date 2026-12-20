"""Development-only matched case replay and restart controls. No acceptance credit."""
from argparse import ArgumentParser
from copy import deepcopy
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checkpoints import Journal, publish
import dispatch
import framework_equivalence as controls
import framework_replay_parts as parts
import operations as ops
import panel_inputs
import predecessor as p
import replay_jobs as jobs
import runner
import schedule

WORKERS = (1, 2, 4, 6)


def equivalent(report):
    """Compare after validating both reports. Kernel logs are exact multisets,
    inventory logs include random temporary paths, and timings are separate.
    """
    d = deepcopy(report)
    d.pop("wall_s")
    for row in d["rows"]:
        for stage in row["stages"]:
            for k in ("peak_kib", "wall_s", "log_sha256"):
                stage.pop(k)
    return d


def reference(A, original, done, src, roots, output, writing):
    if writing:
        output.mkdir()
    answers = []
    for root in roots:
        folder = output / root.name
        record = dict(path=str(folder), commands=[] if writing else p.read(folder/"commands.json"))
        step = A.Step(original, record, done, not writing)
        step.src = src
        result = folder / "checked"
        step.call(*A.plan.PY, A.plan.CHECKER, "cases", root, result)
        p.require(step.index == len(record["commands"]) == 1, "reference command count")
        reader = parts.frozen(src)
        report = reader.validated(result)
        p.same([report["input"], report["kind"], report["passed"]],
               [str(root), root.name, len(panel_inputs.FAMILIES)], "reference selection")
        answers.append(report)
    return answers


def compare(A, original, done, src, path, roots, base, folder, count, lease, writing):
    if writing:
        folder.mkdir()
    j = Journal(folder, dict(base=base, workers=count), A.Tree(), writing=writing)
    env = dict(A.environment(), THESEUS=str(done["current-build"]/"theseus"))
    reports = []
    for root in roots:
        label = "sample-" + root.name
        attempt, coverage = ops.cases(j, label, src, root, len(panel_inputs.FAMILIES),
                                      base, path, env, count, lease)
        report = p.read(attempt / "checked/summary.json")
        p.same(report["module_count"], coverage["modules"], "merged modules")
        reports.append(report)
    j.check_complete()
    perf = schedule.validate(j)
    p.same([perf["reports"], perf["measured_workers"], perf["missing_reports"]], [2, 12, []],
           "completed benchmarks")
    p.require(all(e["stats"]["workers"] == count for e in j.scheduling), "worker counts")
    return reports, dict(schedule=perf, journal=j.head)


def timed(folder, name, writing, action):
    before = ops.costs()
    answer = action()
    metrics = folder / (name + ".json")
    if writing:
        stats = ops.costs()
        for k in ("elapsed_s", "cpu_s"):
            stats[k] -= before[k]
        publish(metrics, stats)
    measurement = p.read(metrics)
    p.require(measurement["elapsed_s"] > 0 and measurement["cpu_s"] > 0, "missing benchmark costs")
    return answer, measurement


def restart(A, done, src, path, root, base, folder, lease, writing):
    """Use a disposable journal, never tamper with any original or timed record."""
    env = dict(A.environment(), THESEUS=str(done["current-build"]/"theseus"))
    reader = parts.Reader(src, root, path)
    tasks = [jobs.case_task(reader, "control", name, base) for name in reader.names[:3]]
    first, second, last = (task.name for task in tasks)

    def run(j, subset):
        return dispatch.dispatch(j, "control", subset, env, 1, lease)

    if writing:
        folder.mkdir()
        j = Journal(folder, dict(control=base), A.Tree(), writing=True)
        initial = run(j, tasks[:2])
        before = j.certificate(first)
        broken = initial[second][0].path / "result/summary.json"
        broken.write_text("incomplete")
        controls.rejected(lambda: run(Journal(folder, dict(control=base), A.Tree()), tasks),
                          "stale artifact")
        # Simulate a crash after publication of begin but before a terminal receipt.
        t, _ = j.lookup(last, dict(attempt="interruption control"))
        (t.path/"partial").write_text("no exit")
        controls.rejected(lambda: Journal(folder, dict(control=base), A.Tree()), "requires resume")
        start = monotonic()
        j = Journal(folder, dict(control=base), A.Tree(), writing=True, repair=True)
        run(j, tasks)
        p.same(before, j.certificate(first), "repeated intact checkpoint")
        p.same(dict(j.cache), dict(hits=1, artifact=1, misses=2), "recovery workload")
        publish(folder/"recovery.json", dict(wall_s=monotonic()-start, reused=before))
    j = Journal(folder, dict(control=base), A.Tree())
    start = monotonic()
    run(j, tasks)
    check_time = monotonic()-start
    j.check_complete()
    p.same(dict(j.counts), {first: 1, second: 2, last: 2}, "recovery counts")
    p.same(dict(j.history), dict(begin=5, interrupted=1, ok=4, invalidate=1, pool=2), "recovery history")
    record = p.read(folder/"recovery.json")
    p.same(j.certificate(first), record["reused"], "reused control")
    p.same(dict(j.cache), dict(hits=3), "unchanged restart")
    print("Three validated hits without execution in", check_time, "seconds", flush=True)
    return dict(history=dict(j.history), evidence=j.head, telemetry=schedule.validate(j), **record)


def panel_roots(A, development, info, selected):
    """Select both new outputs from the pilot journal, never a prior timing reference."""
    p.same(info["output"], str(development), "pilot location")
    j = Journal(development, info, A.Tree())
    p.same(j.head, selected["ledger"], "generation pilot journal")
    split = "launches" in selected
    seed = "sample-seed" if split else "sample-launch"
    roots = {}
    for name, label in [("proof-20261218", seed), ("frozen", "sample")]:
        p.require(label in j.valid, f"missing generation job {label}")
        trial, receipt = j.valid[label]
        p.same(j.snapshot(trial), receipt["seal"], f"stale generation job {label}")
        stage = p.canonical(trial.path/"result/job")
        p.require(stage.is_dir() and stage.is_relative_to(development/"jobs"), "foreign development inputs")
        if label == "sample":
            p.same(str(stage), selected["generated"], "generated campaign location")
        elif not split:
            p.same(str(stage), selected["legacy"], "launch location")
        roots[name] = stage
    return roots


def pilot(A, original, out, lease, writing, development=None):
    start = monotonic()
    ctx, done = runner.context_for(A, original, out, pilot=True)
    if development is not None:
        info = p.read(development/"context.json")
        selected = p.read(development/"pilot.json")
        p.same(info["compatibility"], ctx["compatibility"], "generation pilot origin")
        p.same(selected["context"], p.key(info), "generation pilot context")
        p.require(selected["purpose"] == "development only", "wrong campaign mode")
        ctx["pilot"] = p.key(selected)
        done.update(panel_roots(A, development, info, selected))
    else:
        p.require("frozen" in done, "use --development with a checked generation pilot")
    if writing:
        publish(out/"inputs.json", ctx)
    p.same(p.read(out/"inputs.json"), ctx, "benchmark inputs")
    print("Validated benchmark context in", monotonic()-start, "seconds", flush=True)
    # Read-only revalidation reconstructs the small panel in a new private
    # temporary directory. Its path is absent from the normalized inputs.
    with TemporaryDirectory() as tmp:
        sandbox = out if writing else Path(tmp).resolve()
        original_controls = controls.panel(A, original, sandbox / "controls")
        selected = panel_inputs.prepare(A, done, sandbox / "panel")
        roots = [out/"panel"/root.name for root in selected]
        snapshot = A.Tree().snapshot(sandbox/"panel")
        p.same(A.Tree().snapshot(out/"panel"), snapshot, "private panel")
        p.same(A.Tree().snapshot(out/"controls"), A.Tree().snapshot(sandbox/"controls"),
               "development controls")
    print("Checked development controls and matched panel", flush=True)
    copy = out/"engine"
    if writing:
        copy.mkdir()
    receipt, prepare_time = timed(out, "preparation", writing, lambda:
        jobs.prepare(A, original, copy, ctx["compatibility"]["original"]["header"], ctx["system"], writing))
    src, path = copy/"current", receipt["lean_path"]
    base = p.key([ctx, receipt, snapshot])
    prior, timing = timed(out, "original", writing, lambda:
        reference(A, original, done, src, roots, out/"reference", writing))
    expected = [equivalent(d) for d in prior]
    reference_s = timing["elapsed_s"]
    print("Original serial replay", reference_s, "seconds", flush=True)
    arms = {}
    for n in WORKERS:
        folder = out / f"workers-{n}"
        (reports, arm), usage = timed(out, f"trial-{n}", writing, lambda:
            compare(A, original, done, src, path, roots, base, folder, n, lease, writing))
        p.same([equivalent(d) for d in reports], expected, f"serial vs {n} workers")
        arms[str(n)] = dict(usage=usage, ratio=reference_s/usage["elapsed_s"], **arm)
        print(n, "requested,", arm["schedule"]["max_running"], "observed,",
              usage["elapsed_s"], "seconds", flush=True)
        if writing:
            begin = monotonic()
            again = compare(A, original, done, src, path, roots, base, folder, n, lease, False)
            p.same(again, (reports, arm), "unchanged restart")
            publish(folder/"recheck.json", dict(wall_s=monotonic()-begin))
        arms[str(n)]["unchanged_read"] = p.read(folder/"recheck.json")
    recovery = restart(A, done, src, path, roots[0], base, out/"interruption", lease, writing)
    p.same(A.Tree().snapshot(out/"panel"), snapshot, "panel drift")
    p.same(jobs.prepare(A, original, copy, ctx["compatibility"]["original"]["header"], ctx["system"], False),
           receipt, "engine drift")
    proof_counts = dict(cases=sum(d["passed"] for d in prior), modules=sum(d["module_count"] for d in prior))
    p.same(proof_counts["cases"], 12, "panel denominator")
    result = dict(purpose="development only", inputs=base, controls=original_controls, reference=timing,
                  panel=snapshot, normalized=p.key(expected), selected=proof_counts, arms=arms,
                  recovery=recovery, engine=receipt, preparation=prepare_time,
                  original_seal=A.Tree().snapshot(out/"reference"))
    if writing:
        publish(out/"comparison.json", result)
    p.same(p.read(out/"comparison.json"), result, "matched development report")
    print("Checked", proof_counts, "at all counts", flush=True)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("run", "check"))
    cli.add_argument("reader", type=p.canonical)
    cli.add_argument("original", type=p.canonical)
    cli.add_argument("out", type=p.canonical)
    cli.add_argument("--development", type=p.canonical)
    args = cli.parse_args()
    A = p.load(args.reader)
    for root in (args.original, args.reader, runner.PROJECT):
        p.require(not args.out.is_relative_to(root) and not root.is_relative_to(args.out), "isolated output")
    writing = args.action == "run"
    if writing:
        args.out.mkdir()
    with p.lock(args.original/"lock"), p.lock(args.out/"lock", create=writing) as lease:
        if writing:
            p.supervise()
        pilot(A, args.original, args.out, lease, writing, args.development)


if __name__ == "__main__":
    main()
