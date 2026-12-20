"""Time the same sixteen previously published proof tasks before adopting early dispatch."""
from argparse import ArgumentParser
from pathlib import Path
import sys
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checkpoints import Journal, publish
import dispatch
import framework_replay_parts as parts
import generation
import predecessor as p
import runner
import schedule


def comparison(A, original, job):
    """Full regeneration and report checking are mandatory in both arms."""
    root = job / "campaign"
    data = p.read(root/"report.json")
    data.pop("elapsed_by_family_s")
    inputs = p.read(root/"inputs.json")
    r = parts.frozen(original/"current")
    answers, objects, native = {}, {}, {}
    for group in A.plan.GROUPS:
        report = data["parts"][group]
        for row in report["records"]:
            row.pop("elapsed", None)
            row.pop("wall_s", None)
        run = A.plan.one_dir(root/group)
        header, plan = r.case_plan(run)
        p.same(header["kind"], "framework", "pilot arm")
        for case in plan:
            key, name = case["family"], case["directory"]
            p.require(key not in answers and case["point"] == generation.groups.PILOT, "wrong pilot draws")
            files = r.files(run, case, "framework")
            record = p.read(run/name/("selection.json" if group == "selected" else "result.json"))
            modules = files["files"]
            answers[key] = dict(case=case, sources={m: d["source_sha256"] for m, d in modules.items()},
                                source=files["source_sha256"], modules=files["modules"],
                                observations={k: v for k, v in record.items() if k in (
                                    "spec", "diagnostics", "fixed", "search", "search_status", "coalesced",
                                    "nodes", "fuel", "controls", "stage", "automatic_client", "automatic_body")})
            objects[key] = {m: d["olean_sha256"] for m, d in modules.items()}
            native[key] = record["native"]
            p.require(len(native[key]) == 4, "wrong pilot native count")
    p.same(sorted(answers), sorted(A.plan.DENOMINATORS), "pilot case inventory")
    return dict(inputs=inputs, report=data, rows=answers), objects, native


def compare(A, original, reference, generated):
    before, old, native = comparison(A, original, reference)
    after, new, measured = comparison(A, original, generated)
    p.same(before, after, "proof plans, controls, sources, classes and observations")
    differences = {}
    for family, values in native.items():
        if values != measured[family]:
            # FIFO native schedules are free to differ. Both independent
            # validators checked every observation against the same oracle.
            p.require(family == "fifo", f"native difference {family}")
            differences[family] = dict(reference=values, generated=measured[family])
    changed = {f: [m for m in old[f] if old[f][m] != new[f][m]] for f in old}
    return dict(semantic=p.key(before), modules=sum(len(x) for x in old.values()),
                old=p.key(old), new=p.key(new), changed_objects=changed, native=native,
                native_changes=differences, totals=before["report"]["totals"])


def evaluate(A, j, original, context, lease, workers):
    base = p.key(context)
    env = A.environment()
    old = generation.task(A, j, original, base, "sample-reference", generation.SEED_MIB)
    launch = generation.task(A, j, original, base, "sample-launch", generation.SEED_MIB)
    batch = dispatch.dispatch(j, "pilot-reference", [old, launch], env, 1, lease)
    ref, _ = generation.unpack(batch[old.name])
    legacy, _ = generation.unpack(batch[launch.name])
    print("Checked original development selection and launch inputs", flush=True)
    tasks = generation.order(generation.leaves(A, j, original, base, "sample").values())
    new = dispatch.dispatch(j, "pilot-workers", tasks, env, workers, lease)
    merged, _ = generation.unpack(generation.assemble(A, j, original, base, "sample", new, lease))
    match = compare(A, original, ref, merged)
    j.check_complete()
    p.same(len(j.seen), 16, "development job count")
    stats = schedule.validate(j)
    return dict(purpose="development only", context=base, ledger=j.head, comparison=match,
                telemetry=stats, original=str(ref), legacy=str(legacy), generated=str(merged))


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("run", "check", "resume"))
    cli.add_argument("reader", type=p.canonical)
    cli.add_argument("original", type=p.canonical)
    cli.add_argument("out", type=p.canonical)
    cli.add_argument("--workers", type=int, default=3, choices=range(1, 7))
    args = cli.parse_args()
    A = p.load(args.reader)
    for root in [args.original, A.HERE, runner.PROJECT]:
        p.require(not args.out.is_relative_to(root) and not root.is_relative_to(args.out), "pilot location")
    if args.action == "run":
        args.out.mkdir()
    writing = args.action != "check"
    with p.lock(args.original/"lock"), p.lock(args.out/"lock", create=writing) as lease:
        if writing:
            p.supervise()
        start = monotonic()
        ctx, _ = runner.context_for(A, args.original, args.out, pilot=True)
        ctx["schema"] = "theseus-development-generation-1"
        if args.action == "run":
            publish(args.out/"context.json", ctx)
        p.same(p.read(args.out/"context.json"), ctx, "pilot context")
        j = Journal(args.out, ctx, A.Tree(), writing=writing)
        report = evaluate(A, j, args.original, ctx, lease, args.workers)
        path = args.out/"pilot.json"
        if writing and not path.exists():
            publish(path, report)
        p.same(p.read(path), report, "pilot report")
        print(report["comparison"], "elapsed", monotonic()-start, flush=True)


if __name__ == "__main__":
    main()
