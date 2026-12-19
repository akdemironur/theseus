"""Opt-in cross-check of the framework comparison against the launch manifest."""
from argparse import ArgumentParser
from collections import Counter
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from math import ceil, isfinite
from statistics import fmean, median
from time import monotonic

from comparison_cases import DENOMINATORS, spec_hash
from comparison_validation import read, regenerate, require, same
from proof_campaign import ROOT, draws
from source_views import digest, write

DRIVERS = {
    "scalar": "scalar_comparison", "guard": "guard_comparison",
    "reverse": "range_clients", "selected": "selected_clients",
    "search": "search_launch", "fifo": "fifo_launch",
}
HASHES = ("source_sha256", "spec_sha256", "structure_sha256")


def manifest():
    with (ROOT / "verification/draws.tsv").open() as f:
        items = list(csv.DictReader(f, delimiter="\t"))
    same(dict(Counter(x["family"] for x in items)), DENOMINATORS, "launch denominator")
    return [(r["family"], (r["seed"] + ":" if r["kind"] == "draw" else "edge-") + r["index"],
             r["kind"], *(r[k] for k in HASHES)) for r in items]


def expected(seed, tests, point):
    if seed is None:
        return [r for r in manifest() if point is None or r[1] == point]
    settings = {"EPHYRA_SEED": str(seed), "EPHYRA_TESTS": str(tests)}
    with TemporaryDirectory() as tmp, regenerate(Path(tmp), settings, True):
        return [(family, key, origin, digest(c.render("source")), spec_hash(c.spec()),
                 digest(c.structure())) for family in DENOMINATORS
                for origin, key, c in draws(family)]


ASSISTED = {"mini", "dynamic", "refarray"}
MERGED = {"ring", "refarray", "history", "mini"}
SCALAR = {"reference", "branch", "framed", "loop"}


def check_rows(group, report):
    """Reconcile proof classes per source before summing across drivers."""
    counts = Counter()
    for r in report["records"]:
        family = r["family"]
        expected = "scalar" if family in SCALAR else family if family in DRIVERS else "selected"
        same(group, expected, "wrong driver for family")
        if group in ("scalar", "guard"):
            loop = family == "loop"
            first = {"caller": True}
            if group == "guard":
                first["client"] = True
                same(r["cut_class"], "assisted", "release class")
                same(r["body_class"], "assisted", "guard body class")
            else:
                first["implementation"] = True
                if loop:
                    first["increment"] = True
                same(r["body_class"], "annotated" if loop else "specification-only", "body class")
            same(r["first"], first, "first attempts")
        else:
            same(r["automatic_client"], family not in ASSISTED, "invocation class")
        probes = r["controls"]
        if group == "selected":
            require(type(probes) is int and probes >= 0, "invalid control count")
        else:
            require(type(probes) is list, "missing control names")
        require(type(r["audited"]) is int and r["audited"] > 0, "missing proof audit")
        counts["controls"] += probes if group == "selected" else len(probes)
        counts["audited"] += r["audited"]
        counts["automatic_clients"] += family not in ASSISTED
        counts["automatic_bodies"] += group == "scalar"
        counts["annotated_bodies"] += family == "loop"
        counts["callback_bodies"] += family == "loop"
        counts["assisted_bodies"] += group in ("guard", "reverse")
        counts["assisted_cuts"] += group == "guard"
        if family == "fifo":
            require(type(r["schedules"]) is int and r["schedules"] > 0, "missing schedules")
            require(type(r["complete_search"]) is bool, "missing schedule search status")
            counts["schedules"] += r["schedules"]
        else:
            same(r.get("complete_search", True), True, "incomplete sequential search")
            same(r.get("schedules", 0), 0, "spurious schedule")
        counts["complete_searches"] += r.get("complete_search", True)
    for key, value in counts.items():
        same(report.get(key, 0), value, f"{group} {key}")
    return counts


def durations(rows):
    """Per-case elapsed time. Drivers have different shared setup costs."""
    times = [r.get("wall_s", r.get("elapsed")) for r in rows]
    require(all(type(t) in (float, int) and isfinite(t) and t > 0 for t in times), "invalid case time")
    high = max(times)
    return dict(n=len(times), mean=fmean(times), median=median(times),
                p95=sorted(times)[ceil(.95 * len(times)) - 1], maximum=high,
                slowest=[r["point"] for t, r in zip(times, rows, strict=True) if t == high])


def combine(parts, wanted, full):
    same(sorted(parts), sorted(DRIVERS), "driver set")
    require(wanted and len({r[:3] for r in wanted}) == len(wanted), "empty or duplicate plan")
    union = []
    counts = Counter()
    for group, report in parts.items():
        rows = report["records"]
        same(report["planned"], len(rows), group + " plan")
        same(report["passed"], len(rows), group + " successes")
        same(report["complete_frozen"], full, group + " frozen coverage")
        same(report["native"], 4 * len(rows), group + " native")
        counts.update(check_rows(group, report))
        counts.update(passed=len(rows), native=4*len(rows))
        for r in rows:
            union.append((r["family"], r["point"], r["origin"], *(r[k] for k in HASHES)))
    same(sorted(union), sorted(wanted), "families, draws, origins or digests")
    families = Counter(r[0] for r in union)
    assisted = sum(families[f] for f in ("mini", "refarray", "dynamic"))
    same(counts["automatic_clients"], len(wanted) - assisted, "automatic caller count")
    same(counts["automatic_bodies"], sum(families[f] for f in ("reference", "branch", "framed", "loop")),
         "top-level scalar body count")
    same(counts["annotated_bodies"], families["loop"], "invariant annotations")
    same(counts["callback_bodies"], families["loop"], "separate callback count")
    same(counts["assisted_bodies"], families["reverse"] + families["guard"], "assisted body count")
    same(counts["assisted_cuts"], families["guard"], "assisted release obligations")
    require(len(union) - families["fifo"] <= counts["complete_searches"] <= len(union),
            "incomplete companion searches")
    merged = sum(families[f] for f in MERGED)
    concurrent = families["fifo"]
    serial = len(union) - concurrent
    searches = dict(depth_first=serial - merged, coalesced=merged, concurrent=concurrent,
                    exhaustive_concurrent=counts["complete_searches"] - serial,
                    scheduled_histories=counts["schedules"])
    if full:
        same(searches, dict(depth_first=210, coalesced=78, concurrent=21,
                            exhaustive_concurrent=4, scheduled_histories=34), "frozen execution modes")
    elapsed = {f: durations([r for part in parts.values() for r in part["records"] if r["family"] == f])
               for f in families}
    known = {r[3] for r in manifest()}
    return dict(complete_frozen=full, planned=len(wanted), families=dict(families),
                sources=len({r[3] for r in union}), shapes=len({(r[0], r[5]) for r in union}),
                overlapping_launch_draws=sum(r[3] in known for r in union),
                assisted_clients=assisted, totals=dict(counts), searches=searches,
                elapsed_by_family_s=elapsed, parts=parts)


def validate(group, directory, seed, tests):
    if group in ("reverse", "search", "fifo"):
        from launch_report import validate
        return validate(directory, group, seed=seed, tests=tests)
    if group == "selected":
        from selected_report import validate
    elif group == "guard":
        from guard_report import validate
    else:
        from scalar_report import validate
    return validate(directory)


def inputs():
    roots = [ROOT / "fuzz", ROOT / "Theseus", ROOT / "scripts", ROOT / "tests"]
    files = [ROOT / "verification/draws.tsv", ROOT / "lake-manifest.json", ROOT / "Theseus.lean"]
    for d in roots:
        for p in d.rglob("*"):
            if p.suffix in (".lean", ".rs", ".py") and "target" not in p.relative_to(d).parts:
                files.append(p)
    return {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in sorted(files)}


def check_or_run(root, seed, tests, point, execute):
    root = root.resolve()
    frozen = seed is None
    spec = dict(seed=seed, tests=tests, point=point, files=inputs())
    env = {k: v for k, v in os.environ.items() if not k.startswith("EPHYRA_")}
    env["LEAN_NUM_THREADS"] = "1"
    cli = Path(env.get("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve()
    spec["cli"] = sha256(cli.read_bytes()).hexdigest()
    env["THESEUS"] = str(cli)
    if not frozen:
        env.update(EPHYRA_SEED=str(seed), EPHYRA_TESTS=str(tests))
    if execute:
        root.mkdir()
        write(root / "inputs.json", spec)
    else:
        same(read(root / "inputs.json"), spec, "campaign settings or sources")
    subprocess.run(["cargo", "build", "--manifest-path", "fuzz/Cargo.toml", "--locked",
                    "--example", "proofs"], cwd=ROOT, env=env, check=True)
    wanted = expected(seed, tests, point)
    require(wanted, "no inputs")
    parts, failures = {}, {}
    for group, name in DRIVERS.items():
        target = root / group
        command = ["-B", f"fuzz/{name}.py",
                   "--frozen" if frozen else "--draw" if group == "scalar" else "--direct"]
        if point:
            command += ["--point", point]
        try:
            if execute:
                target.mkdir()
                start = monotonic()
                with (target / "run.log").open("x") as log:
                    result = subprocess.run([sys.executable, *command], cwd=ROOT, stdout=log,
                                            stderr=subprocess.STDOUT, env=dict(env, TMPDIR=str(target)))
                write(target / "command.json", dict(argv=command, status=result.returncode,
                                                   wall_s=monotonic()-start))
            saved = read(target / "command.json")
            same(saved["argv"], command, group + " command")
            same(saved["status"], 0, group + " exit status")
            work, = (p for p in target.iterdir() if p.is_dir())
            require(not work.is_symlink(), "linked campaign directory")
            same(sha256((work / "theseus").read_bytes()).hexdigest(), spec["cli"], group + " CLI")
            report = validate(group, work, seed, tests)
            if execute:
                write(target / "report.json", report)
            else:
                same(report, read(target / "report.json"), group + " saved report")
            parts[group] = report
            print(group, report["passed"], "validated", flush=True)
        except (ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError) as error:
            failures[group] = str(error)
            print(group, error, file=sys.stderr, flush=True)
    if failures:
        if execute:
            write(root / "failures.json", failures)
        raise ValueError(f"failed drivers {sorted(failures)} of {len(wanted)} planned inputs")
    summary = combine(parts, wanted, frozen and point is None)
    same(spec["files"], inputs(), "source edit during campaign")
    if execute:
        write(root / "report.json", summary)
    else:
        same(summary, read(root / "report.json"), "combined report")
    return summary


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=("run", "check"))
    ap.add_argument("directory", type=Path)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--frozen", action="store_true")
    mode.add_argument("--seed", type=int)
    ap.add_argument("--tests", type=int)
    ap.add_argument("--point")
    args = ap.parse_args()
    if args.frozen and args.tests is not None or not args.frozen and (
            args.point or not args.tests or args.tests < 1 or args.seed < 0):
        ap.error("use --frozen [--point SEED:INDEX] or --seed N --tests N")
    result = check_or_run(args.directory, args.seed, args.tests, args.point, args.action == "run")
    print(json.dumps({k: v for k, v in result.items() if k != "parts"}, indent=2, sort_keys=True))
