#!/usr/bin/env python3
"""Source-pinned public development checks. No B0, campaign, transfer or acceptance credit."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import catalog as c
import replay
from checkpoints import Journal, publish
from predecessor import canonical, digest, key, lock, read, require, same, supervise

LIMITS = dict(seconds=600, rss_mib=6144)


class Snapshot:
    @staticmethod
    def snapshot(directory):
        files = {}
        for path in sorted(directory.rglob("*")):
            require(not path.is_symlink() and (path.is_file() or path.is_dir()),
                    f"indirect or special file {path}")
            files[str(path.relative_to(directory))] = digest(path) if path.is_file() else None
        return files


def selection(args):
    if args.case:
        require(len(set(args.case)) == len(args.case), "duplicate case")
        return [name for name in c.CASES if name in args.case]
    if args.suite == "smoke":
        return list(c.SMOKE)
    c.inventory()
    return list(c.PLAN)


def context(labels, fresh, out):
    plan = c.manifest(labels)
    return dict(plan, directory=str(out), project=str(c.ROOT), limits=dict(LIMITS, fresh=fresh),
                system=replay.toolchain(), pins=replay.support_pins(plan))


def concise(plan):
    return {name: dict(root=p["root"], modules=p["order"], support=len(replay.support(p)),
                       native=p["native"]) for name, p in plan["cases"].items()}


def templates(plan, fresh):
    tools = {k: {"path": f"{{{k}}}"} for k in ("lean", "checker", "importer")}
    return {name: [dict(stage=tag, argv=args, output=dest)
                   for tag, args, dest in replay.commands(Path("{attempt}"), case,
                                                           {"tools": tools}, fresh)]
            for name, case in plan["cases"].items()}


def job(journal, label, plan, limits):
    case = plan["cases"][label]
    inputs = dict(context=key(plan), case=label, stage=key(case))
    trial, record = journal.lookup(label, inputs)
    if record is None:
        try:
            replay.execute(trial.path, case, plan["system"], plan["pins"], limits)
            result = replay.verify(trial.path, case, plan)
        except BaseException as err:
            journal.finish(trial, "failed", {"error": str(err), "type": type(err).__name__})
            raise
        journal.finish(trial, "ok", result)
    else:
        result = replay.verify(trial.path, case, plan)
        same(record, result, f"receipt {label}")
    return dict(case=label, trial=trial.index, receipt=journal.certificate(label),
                path=str(trial.path), modules=result["checked"], fresh=result["fresh"],
                constants=sum(result["graph"][m]["constants"] for m in result["checked"]),
                stages=len(result["stages"]), elapsed_s=sum(r["wall_s"] for r in result["stages"]),
                peak_kib=max(r["peak_kib"] for r in result["stages"]),
                closure=key(result["closure"]))


def index(plan, journal, rows):
    modules = Counter(m for row in rows for m in row["modules"])
    return dict(scope="public-development", revision=plan["revision"], context=key(plan),
                schema=c.SCHEMA, full_panel=plan["complete"], selection=plan["selection"],
                fresh_per_root=plan["limits"]["fresh"], receipts=journal.head, rows=rows,
                module_arguments=modules.total(), distinct_modules=len(modules),
                repeated={n: k for n, k in modules.items() if k > 1}, history=dict(journal.history))


def drive(args):
    out = canonical(args.out)
    require(not out.is_relative_to(c.ROOT), "choose a fresh external directory")
    writing = args.mode != "check"
    create = args.mode == "run"
    if create:
        labels = selection(args)
        plan = context(labels, args.fresh, out)
        out.mkdir(mode=0o700)
    with lock(out / "lock", create=create) as lock_fd:
        if writing and sys.platform != "darwin":
            supervise()
        if create:
            publish(out / "manifest.json", plan)
        else:
            saved = read(out / "manifest.json")
            labels = saved["selection"]
            require(labels == [n for n in c.CASES if n in labels], "unknown or reordered scope")
            if args.case or args.suite:
                same(labels, selection(args), "required selection")
            if labels == list(c.PLAN):
                c.inventory()
            fresh = saved["limits"]["fresh"]
            require(isinstance(fresh, bool) and (not args.fresh or fresh), "required fresh scope absent")
            plan = context(labels, fresh, out)
            same(saved, plan, "current revision, input or configuration")
        sealed = out / "index.json"
        # A published index is immutable, including when resume is requested.
        writing = writing and not sealed.exists()
        names = {"lock", "manifest.json", "events", "jobs"}
        if sealed.exists():
            names.add("index.json")
        require(not {p.name for p in out.iterdir()} - names, "unexpected run files")
        if not writing:
            require(sealed.is_file(), "incomplete evidence, use resume")
        journal = Journal(out, plan, Snapshot, writing=writing)
        limits = argparse.Namespace(**plan["limits"])
        if sys.platform == "darwin":
            # Darwin has no Linux child subreaper. Keep the run locked in
            # the current worker if the coordinator exits before it does.
            limits.pass_fds = (lock_fd,)
        rows = []
        for label in labels:
            rows.append(job(journal, label, plan, limits))
        journal.check_complete()
        # Recompute pins after all live commands. A source edit during a case
        # invalidates the entire scope, including a completed prefix.
        if writing:
            same(plan, context(labels, limits.fresh, out), "inputs during execution")
        report = index(plan, journal, rows)
        if writing:
            publish(sealed, report)
        same(read(sealed), report, "published index")
        return report


def main():
    require(Path.cwd() == c.ROOT, "run in the project root")
    parser = argparse.ArgumentParser(description=__doc__)
    paths = parser.add_subparsers(dest="mode", required=True)
    for command in ("plan", "run", "resume", "check"):
        sub = paths.add_parser(command)
        group = sub.add_mutually_exclusive_group(required=command == "run")
        group.add_argument("--suite", choices=("panel", "smoke"))
        group.add_argument("--case", action="append", choices=list(c.CASES))
        if command == "plan":
            sub.add_argument("--details", action="store_true", help="include every source and edge")
            sub.add_argument("--fresh", action="store_true", help="show per-root fresh replay")
        else:
            sub.add_argument("out", type=Path)
            sub.add_argument("--fresh", action="store_true", help="also require fresh replay per root")
    args = parser.parse_args()
    if args.mode == "plan":
        plan = c.manifest(selection(args))
        report = (dict(plan, commands=templates(plan, args.fresh), limits=LIMITS)
                  if args.details else dict(scope="public-development", schema=c.SCHEMA,
                                            revision=plan["revision"], cases=concise(plan)))
    else:
        report = drive(args)
    print(json.dumps(report, sort_keys=True, indent=2), flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, IndexError) as exc:
        sys.exit(f"development evidence rejected: {exc}")
