"""Opt-in successor to the frozen Theseus serial reproduction. Linux, Python -I -B."""
from argparse import ArgumentParser
from pathlib import Path
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
sys.path.insert(0, str(HERE))
from checkpoints import Journal, publish
import dispatch
import generation
import operations
import predecessor as p
import replay_jobs as jobs
import schedule

SCHEMA = "theseus-continuation-2"


def infrastructure(A):
    """Use only files actually present in a local Git commit, ignoring unrelated work."""
    relative = HERE.relative_to(PROJECT)
    revision = A.git(PROJECT, "log", "-1", "--format=%H", "--", f"{relative}/*.py")
    p.require(len(revision) == 40, "no committed continuation")
    A.git(PROJECT, "merge-base", "--is-ancestor", p.REVISION, revision)
    files = {str(path.relative_to(PROJECT)): p.digest(path) for path in HERE.glob("*.py")}
    inventory = A.git(PROJECT, "ls-tree", "-r", "--name-only", revision, str(relative)).splitlines()
    p.same(sorted(files), sorted(k for k in inventory if k.endswith(".py")), "infrastructure inventory")
    for path in files:
        p.same(A.git(PROJECT, "hash-object", "--no-filters", path),
               A.git(PROJECT, "rev-parse", revision + ":" + path), path)
    return dict(revision=revision, sha256=files, root=str(HERE))


def context_for(A, original, dest, *, pilot=False):
    compatibility, done = p.validate(A, original, pilot=pilot)
    inputs = dict(schema=SCHEMA, compatibility=compatibility, infrastructure=infrastructure(A),
                  output=str(dest), system=jobs.identity(A, original / "current"))
    return inputs, done


def coverage(P, stages, count=p.COUNT):
    p.require(count in (p.EARLY, p.COUNT), "ineligible prefix for acceptance")
    p.same(list(stages), P.STAGES[count:], "successor coverage")
    p.require(not P.PENDING and len(stages) + count == p.STAGES, "incomplete successor")
    for fresh, groups, totals in [(False, P.REPLAY, (618, 3000)), (True, P.GROUPS, (96, 678))]:
        prefix = "fresh-" if fresh else ""
        for metric, count in zip(("cases", "modules"), totals, strict=True):
            actual = sum(stages[prefix + "replay-" + k]["result"][metric] for k in groups)
            p.same([actual, stages[prefix + "aggregate"]["result"][metric]], [count, count], metric)


def completed(A, j, ctx, stages):
    j.check_complete()
    P = A.plan
    count = ctx["compatibility"]["inherited"]
    coverage(P, stages, count)
    required = {"resolver", *stages}
    for label, stage in stages.items():
        p.same(stage["certificate"], j.certificate(label), f"stage seal {label}")
        if label.startswith(("replay-", "fresh-replay-")):
            items = {job for job in j.seen if job.startswith(label + ".")}
            p.same(len(items), stage["result"]["cases"], f"{label} checkpoints")
            required.update(items)
    if count == p.EARLY:
        for arm in ("frozen", "fresh"):
            for key in generation.groups.descriptors(arm == "fresh"):
                required.add(f"{arm}.{key}")
        p.same([stages[arm]["result"]["planned"] for arm in ("frozen", "fresh")], [309, 96],
               "generated totals")
    p.require(j.seen == required and len(required) == (775 if count == p.EARLY else 743),
              "incomplete checkpoint inventory")
    telemetry = schedule.validate(j)
    return dict(schema=SCHEMA, context=p.key(ctx), predecessor=ctx["compatibility"]["predecessor"],
                journal=j.head, events=j.seq, attempts=dict(j.history), stages=stages, complete=True,
                coverage=P.STAGES, inherited=count, successor=len(stages), telemetry=telemetry)


def execute(A, original, j, ctx, done, lease, workers, extension_workers, campaign_workers):
    P = A.plan
    modes = ctx["compatibility"]["modes"]
    prefix = p.key(ctx)
    src, path = operations.engine(A, j, original, ctx)
    resolver = j.certificate("resolver")
    results = {}

    def register(label, folder, coverage):
        p.require(label == P.STAGES[len(done)] and label not in done, f"wrong stage order {label}")
        done[label] = folder
        results[label] = dict(output=str(folder), mode=modes[label], result=coverage,
                              certificate=j.certificate(label))
        print(f"Validated {len(done)}/{len(P.STAGES)} {label}", flush=True)

    def serial(label, dependencies):
        inputs = dict(context=prefix, dependencies={k: j.certificate(k) for k in dependencies})

        def action(work, writing):
            return operations.serial(A, original, label, done, work, src, path, writing)

        attempt, result = operations.single(j, label, inputs, action)
        register(label, attempt / "stage", result)

    count = ctx["compatibility"]["inherited"]
    p.require(count == len(done) and count in (p.EARLY, p.COUNT), "wrong handoff")
    if count == p.EARLY:
        generation.generate(A, j, original, prefix, campaign_workers, lease, register, serial)
    cli = done["current-build"] / "theseus"
    env = dict(A.environment(), THESEUS=str(cli))
    for fresh, groups in [(False, P.REPLAY), (True, P.GROUPS)]:
        stem = "fresh-" if fresh else ""
        dependencies = ["resolver"]
        for group in groups:
            label = stem + "replay-" + group
            root, count = jobs.campaign(P, done, label)
            print(f"Checking {label} ({count} cases)", flush=True)
            attempt, result = operations.cases(j, label, src, root, count, resolver, path,
                                               env, workers, lease)
            register(label, attempt, result)
            dependencies.append(label)
        # No pool is active during either empty-environment replay.
        serial(stem + "aggregate", dependencies)

    tasks = operations.extension_tasks(A, original, prefix)
    print(f"Checking {len(tasks)} extension groups", flush=True)
    batch = dispatch.dispatch(j, "extensions", tasks, A.environment(), extension_workers, lease)
    for name, (trial, row) in batch.items():
        register(name, trial.path / "result/job", row["coverage"])
    serial("tables", list(results))
    return completed(A, j, ctx, results)


def finalize(dest, j, report):
    file = dest / f"summary-{j.head}.json"
    if j.writing and not file.exists():
        publish(file, report)
    p.same(p.read(file), report, "unrestricted coverage report")
    print("Successor report", file, p.digest(file), flush=True)


def run(A, original, dest, args):
    start = monotonic()
    writing = args.action != "check"
    p.require(not args.retry_invalid or args.action == "resume", "repair requires resume")
    for root in [original, PROJECT, A.HERE]:
        p.require(not dest.is_relative_to(root) and not root.is_relative_to(dest),
                  f"overlapping destination {root}")
    if args.action == "run":
        dest.mkdir()
    with p.lock(original / "lock"), p.lock(dest / "lock", create=writing) as lease:
        if writing:
            p.supervise()
        ctx, done = context_for(A, original, dest)
        context_file = dest / "context.json"
        if writing and not context_file.exists():
            p.require(not any(x.name != "lock" and not x.name.startswith(".writing-")
                              for x in dest.iterdir()), "existing work without context")
            publish(context_file, ctx)
        p.same(p.read(context_file), ctx, "context")
        j = Journal(dest, ctx, A.Tree(), writing=writing, repair=args.retry_invalid)
        report = execute(A, original, j, ctx, done, lease, args.workers, args.extension_workers,
                         args.campaign_workers)
        p.same(p.digest(original / "ledger.json"), ctx["compatibility"]["original"]["ledger"],
               "historical ledger")
        p.same(infrastructure(A), ctx["infrastructure"], "orchestration drift")
        finalize(dest, j, report)
        print("Job receipts", dict(j.cache), "publication s", j.publish_s, "wall s", monotonic()-start)
        print("Full successor coverage validated." if not writing else "Run the independent check.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "resume", "check"))
    parser.add_argument("original", type=p.canonical)
    parser.add_argument("dest", type=p.canonical)
    parser.add_argument("--reader", required=True, type=p.canonical)
    parser.add_argument("--workers", type=int, choices=range(1, 7), default=1)
    parser.add_argument("--campaign-workers", type=int, choices=range(1, 7), default=1)
    parser.add_argument("--extension-workers", type=int, choices=range(1, 4), default=1)
    parser.add_argument("--retry-invalid", action="store_true")
    args = parser.parse_args()
    run(p.load(args.reader), args.original, args.dest, args)


if __name__ == "__main__":
    main()
