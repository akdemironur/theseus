"""Opt-in bounded recovery of independent v2 kernel workers, under one lease."""
from argparse import ArgumentParser
from pathlib import Path
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "continuation"))
import runner
from checkpoints import Journal
import dispatch
import operations
import predecessor as p
import replay_jobs as jobs
import schedule

VERSION = "646c981695e914c96395bf8e974896cfde3aa23e"


def retryable(j, label, error, before):
    """Only a first resource stop with an intact, drained pool can retry in place."""
    p.require(isinstance(error, dispatch.pool.PoolError) and not j.poisoned and not j.open
              and j.scheduling and j.seq > before, "uncertain pool state")
    event = j.scheduling[-1]
    last = p.read(j.events / f"{j.seq-1:08d}.json")
    p.require(last["kind"] == "pool" and p.key(last) == j.head and event["label"] == label,
              "no new pool for this group")
    p.same(last["data"], event, "final pool")
    p.same(event["stats"], error.summary, "failed pool summary")
    p.require(error.summary["signum"] is None, "interrupted pool")
    schedule.validate(j)
    failed = set()
    for name, i in event["jobs"].items():
        entry = j.finished[name, i]
        r = entry["result"]
        if entry["kind"] == "ok":
            continue
        if entry["kind"] == "interrupted":
            p.require(r.get("launched") is False and name in error.summary["pending"],
                      "unfinished running job")
            continue
        metrics = r["metrics"]
        p.require(entry["kind"] == "failed" and metrics["status"] == "rss",
                  "non-memory failure")
        mib = p.read(j.trial(name, i, "").path / "request.json")["mib"]
        p.require(type(mib) is int and 0 < mib < 12288 and metrics["peak_kib"] > mib * 1024,
                  "invalid RSS stop or exhausted allowance")
        p.require(not any(j.finished[name, index]["kind"] == "failed" for index in range(i)),
                  "previous failure")
        failed.add(name)
    p.require(any(str(error) == prefix + name for name in failed
                  for prefix in ("worker exceeded budget: ", "worker failed: ")),
              "ineligible supervisor error")
    print("Retained RSS failures", sorted(failed), flush=True)
    return failed


def arm(P, label):
    for stem, groups in (("", P.REPLAY), ("fresh-", P.GROUPS)):
        labels = [stem + "replay-" + group for group in groups]
        if label in labels:
            return labels[labels.index(label):]
    raise ValueError(f"outside case replay: {label}")


def retry_group(reopen, j, label, count, run, failed):
    """A new Journal revalidates the group's receipts. No history is cleared."""
    while True:
        start = j.seq
        try:
            run(j)
            return j
        except dispatch.pool.PoolError as error:
            names = retryable(j, label, error, start)
            p.require(names.isdisjoint(failed) and len(names | failed) <= count,
                      "repeated failure or wrong denominator")
            failed.update(names)
            j = reopen()


def recover(A, original, dest, ctx, inherited, lease, options):
    tree = A.Tree()
    previous = None

    def reopen():
        nonlocal previous
        if previous is not None:
            print("Recovery pass", dict(previous.cache), "publication s", previous.publish_s,
                  "journal", previous.head, flush=True)
        current = Journal(dest, ctx, tree, writing=True)
        if previous is not None:
            p.same(current.head, previous.head, "reopened journal")
        previous = current
        return current

    # The unchanged coordinator must consume every stage and journal entry.
    for _ in range(3):
        j = reopen()
        done = dict(inherited)
        start = j.seq
        try:
            report = runner.execute(A, original, j, ctx, done, lease, options.workers,
                                    options.extension_workers, options.campaign_workers)
            return j, report
        except dispatch.pool.PoolError as error:
            label = A.plan.STAGES[len(done)]
            remaining = arm(A.plan, label)
            stopped = retryable(j, label, error, start)
        # Only finish the current arm. Never cross the aggregate barrier.
        resolver = j.certificate("resolver")
        j = reopen()
        src, path = operations.engine(A, j, original, ctx)
        p.same(j.certificate("resolver"), resolver, "replay resolver")
        env = dict(A.environment(), THESEUS=str(done["current-build"] / "theseus"))
        for group in remaining:
            root, n = jobs.campaign(A.plan, done, group)
            print(f"Recovering {group} ({n} cases)", flush=True)

            def run(current):
                operations.cases(current, group, src, root, n, resolver, path,
                                 env, options.workers, lease)

            j = retry_group(reopen, j, group, n, run, stopped if group == label else set())
    raise ValueError("more than two replay arms interrupted")


def identity(A):
    project = runner.PROJECT
    script = Path(__file__).resolve()
    relative = str(script.relative_to(project))
    commit = A.git(project, "log", "-1", "--format=%H", "--", relative)
    A.git(project, "merge-base", "--is-ancestor", VERSION, commit)
    p.same(A.git(project, "hash-object", "--no-filters", relative),
           A.git(project, "rev-parse", f"{commit}:{relative}"), "recovery launcher")
    return dict(commit=commit, script=str(script), sha256=p.digest(script))


def resume(A, original, dest, options):
    start = monotonic()
    for root in (original, runner.PROJECT, A.HERE):
        p.require(not dest.is_relative_to(root) and not root.is_relative_to(dest),
                  f"overlapping destination {root}")
    with p.lock(original / "lock"), p.lock(dest / "lock") as lease:
        p.supervise()
        launcher = identity(A)
        print("Recovery launcher", launcher, flush=True)
        ctx, done = runner.context_for(A, original, dest)
        p.same(ctx["infrastructure"]["revision"], VERSION, "v2 revision")
        p.same(p.read(dest / "context.json"), ctx, "context")
        j, report = recover(A, original, dest, ctx, done, lease, options)
        p.same(p.digest(original / "ledger.json"), ctx["compatibility"]["original"]["ledger"],
               "historical ledger")
        p.same(runner.infrastructure(A), ctx["infrastructure"], "orchestration drift")
        p.same(identity(A), launcher, "changed launcher")
        runner.finalize(dest, j, report)
        print("Job receipts", dict(j.cache), "publication s", j.publish_s, "wall s", monotonic()-start)
        print("Run the independent check.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("original", type=p.canonical)
    parser.add_argument("dest", type=p.canonical)
    parser.add_argument("--reader", required=True, type=p.canonical)
    parser.add_argument("--workers", type=int, choices=range(1, 7), default=1)
    parser.add_argument("--campaign-workers", type=int, choices=range(1, 7), default=1)
    parser.add_argument("--extension-workers", type=int, choices=range(1, 4), default=1)
    args = parser.parse_args()
    resume(p.load(args.reader), args.original, args.dest, args)
