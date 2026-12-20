"""Run the frozen comparison drivers independently, then reconstruct their campaign.

The coordinator authenticates the cwd, build and each immutable leaf and
owns scheduling and failure retention. Each leaf gets exactly one Step.call
with descriptors()[key], env(fresh), and its private TMPDIR. No command from
a receipt is executed. Assembly validates with the original Python readers
and then runs the unmodified framework_campaign.py check in a fresh process.
"""
from collections import Counter
import json
from math import isfinite
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import framework_selected_parts as selected
from predecessor import canonical, digest, read, require, same


DRIVERS = {"scalar": "scalar_comparison", "guard": "guard_comparison", "reverse": "range_clients",
           "selected": "selected_clients", "search": "search_launch", "fifo": "fifo_launch"}
CAMPAIGN = "fuzz/framework_campaign.py"
SCRIPT = "883f4a63419e8f2d796d6a70e5473142f447f6974346a8be12247cfc4a652aa7"
FRESH, TESTS, PILOT = 71849361, 6, "20261218:0"
PY = ["python3", "-B"]


def env(fresh):
    return dict(EPHYRA_SEED=str(FRESH), EPHYRA_TESTS=str(TESTS)) if fresh else {}


def settings(fresh, pilot):
    require(type(fresh) is bool and type(pilot) is bool and not (fresh and pilot), "invalid campaign mode")
    if fresh:
        return ["--seed", str(FRESH), "--tests", str(TESTS)]
    return ["--frozen", "--point", PILOT] if pilot else ["--frozen"]


def arguments(group, fresh, pilot):
    # framework_campaign.check_or_run records each command without the interpreter.
    options = settings(fresh, pilot) if not fresh else ["--draw" if group == "scalar" else "--direct"]
    return ["-B", f"fuzz/{DRIVERS[group]}.py", *options]


def descriptors(fresh, pilot=False):
    settings(fresh, pilot)
    result = {}
    for group in DRIVERS:
        if group == "selected":
            result.update(selected.descriptors(fresh, pilot))
        else:
            result[group] = ["python3", *arguments(group, fresh, pilot)]
    return result


def single(directory):
    result, = canonical(directory).iterdir()
    require(canonical(result).is_dir(), f"missing work directory in {directory}")
    return result


def leaf(out, argv, fresh, cli):
    out = canonical(out)
    command, = read(out / "commands.json")
    same(command["argv"], argv, "campaign leaf invocation")
    src = canonical(command["cwd"])
    same(digest(src / CAMPAIGN), SCRIPT, "campaign version")
    same([command["code"], command["log"]], [0, "000.log"], "campaign leaf exit")
    for k in ("started", "wall_s"):
        v = command[k]
        require(type(v) in (int, float) and isfinite(v) and v > 0, f"invalid leaf {k}")
    options = command["settings"]
    same({k: v for k, v in options.items() if k.startswith("EPHYRA_")},
         dict(env(fresh), EPHYRA_REGRESSIONS_DIR=str(out / "regressions-0")), "campaign draw environment")
    same([options["TMPDIR"], options["THESEUS"]], [str(out / "tmp"), str(cli)], "private paths")
    work = single(out / "tmp")
    log = canonical(out / "000.log").read_bytes()
    require(log.startswith(os.fsencode(work) + b"\n"), f"redirected campaign {work}")
    for file in work.rglob("*"):
        if file.is_symlink():
            require(file.name in selected.LINKS and file.readlink() == src / file.name
                    and file.resolve(strict=True) == src / file.name, f"unexpected campaign link {file}")
    return work, command, log


def inventory(root):
    """Cases include build links to their own sealed checkout. Never dereference in the copy."""
    contents = {}
    for p in canonical(root).iterdir():
        require(not p.is_symlink(), f"indirect campaign entry {p}")
        contents[p.name] = [p.stat().st_mode, selected.inventory(p) if p.is_dir() else digest(p)]
    return contents


def save(path, data, replay):
    path = canonical(path)
    if not replay:
        with path.open("xb") as f:
            f.write(data)
    require(path.is_file() and path.read_bytes() == data, f"changed campaign receipt {path}")


def collect(step, root, group, leaves, fresh, pilot):
    replay = step.replay
    target = canonical(root / group)
    if not replay:
        target.mkdir()
    args = arguments(group, fresh, pilot)
    if group == "selected":
        keys = ["selected-" + f for f in selected.COUNTS]
        parts = {f: leaves["selected-" + f][0] for f in selected.COUNTS}
        dest = target / "theseus-selected-merged"
        selected.merge(parts, dest, FRESH if fresh else None, TESTS if fresh else None,
                       point=PILOT if pilot else None, replay=replay)
        # The original check requires the logical argv and exit status. Preserve
        # the actual worker invocations and label the logical record explicitly.
        commands = {k: leaves[k][1] for k in keys}
        start = min(c["started"] for c in commands.values())
        finish = max(c["started"] + c["wall_s"] for c in commands.values())
        receipt = dict(argv=args, status=0, logical_only=True, workers=commands,
                       wall_s=finish-start, timing="span of worker starts through last exit")
        log = b"".join(f"--- {k} ---\n".encode() + leaves[k][2] for k in keys)
    else:
        work, command, log = leaves[group]
        dest = target / work.name
        if not replay:
            shutil.copytree(work, dest, symlinks=True)
        same(inventory(dest), inventory(work), f"{group} campaign copy")
        receipt = dict(argv=args, status=command["code"], wall_s=command["wall_s"])
    same(str(step.P.one_dir(target)), str(dest), f"{group} evidence")
    save(target / "command.json", (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode(), replay)
    save(target / "run.log", log, replay)


def seal(root):
    names = ["inputs.json", "report.json", *(g + "/report.json" for g in DRIVERS)]
    return "comparison receipts " + json.dumps({k: digest(root / k) for k in names}, sort_keys=True)


def assemble(step, fresh, leaves, pilot=False):
    """Live and read-only paths. The coordinator also checks Step and journal receipts."""
    plan = step.P
    same([plan.PY, plan.FRESH, plan.GROUPS], [PY, FRESH, list(DRIVERS)], "comparison protocol")
    same(digest(step.src / CAMPAIGN), SCRIPT, "campaign version")
    jobs = descriptors(fresh, pilot)
    same(sorted(leaves), sorted(jobs), "comparison job set")
    build = step.done["current-build"]
    parts = {k: leaf(leaves[k], cmd, fresh, build / "theseus") for k, cmd in jobs.items()}
    require(len({c["cwd"] for _, c, _ in parts.values()}) == len(parts), "shared worker checkout")
    root = canonical(step.out / "campaign")
    if not step.replay:
        root.mkdir()
    for group in DRIVERS:
        collect(step, root, group, parts, fresh, pilot)
    flags = settings(fresh, pilot)
    generated = step.call(*PY, str(Path(__file__).resolve()), "reports", root, *flags)
    checked = step.call(*PY, CAMPAIGN, "check", root, *flags)
    same(sorted(p.name for p in root.iterdir()), sorted([*DRIVERS, "inputs.json", "report.json"]),
         "comparison evidence files")
    require(generated.read_text().splitlines()[-1] == seal(root), "changed comparison reports")
    data = read(root / "report.json")
    expected = ({k: TESTS if fresh else 1 for k in plan.DENOMINATORS}
                if fresh or pilot else plan.DENOMINATORS)
    n = sum(expected.values())
    full = not (pilot or fresh)
    same([data["families"], sorted(data["parts"]), data["complete_frozen"],
          data["totals"]["passed"], data["planned"], data["totals"]["native"]],
         [expected, sorted(DRIVERS), full, n, n, 4*n], "generated campaign")
    observed = Counter()
    for group in DRIVERS:
        target = root / group
        work = plan.one_dir(target)
        same(sorted(p.name for p in target.iterdir()),
             sorted([work.name, "command.json", "run.log", "report.json"]), f"{group} evidence files")
        plan.proof_origin(step.src, build, work)
        report = read(target / "report.json")
        same(report, data["parts"][group], f"{group} part")
        size = len(report["records"])
        same([report["planned"], report["passed"], report["native"], report["complete_frozen"]],
             [size, size, 4*size, full], f"{group} counts")
        observed.update(row["family"] for row in report["records"])
    same(dict(observed), expected, "campaign record count")
    result = {k: v for k, v in data.items() if k != "parts"}
    require(checked.read_text().endswith(json.dumps(result, indent=2, sort_keys=True) + "\n"),
            "missing frozen comparison check output")
    return result


def reports(c, root, fresh, pilot):
    """Original run-side checks on the copied results. No generated commands are replayed."""
    same(list(c.DRIVERS.items()), list(DRIVERS.items()), "frozen driver order")
    seed, tests = (FRESH, TESTS) if fresh else (None, None)
    point = PILOT if pilot else None
    cli = Path(os.environ["THESEUS"]).resolve()
    spec = dict(seed=seed, tests=tests, point=point, files=c.inputs(), cli=digest(cli))
    c.write(root / "inputs.json", spec)
    options = {k: v for k, v in os.environ.items() if not k.startswith("EPHYRA_")}
    options.update(env(fresh), THESEUS=str(cli), LEAN_NUM_THREADS="1")
    subprocess.run(["cargo", "build", "--manifest-path", "fuzz/Cargo.toml", "--locked",
                    "--example", "proofs"], cwd=c.ROOT, env=options, check=True)
    wanted = c.expected(seed, tests, point)
    require(wanted, "no campaign inputs")
    parts, failures = {}, {}
    for group in DRIVERS:
        target = root / group
        try:
            command = c.read(target / "command.json")
            c.same(command["argv"], arguments(group, fresh, pilot), group + " invocation")
            c.same(command["status"], 0, group + " exit")
            work, = (p for p in target.iterdir() if p.is_dir())
            c.same(digest(canonical(work) / "theseus"), spec["cli"], group + " CLI")
            parts[group] = c.validate(group, work, seed, tests)
            c.write(target / "report.json", parts[group])
            print(group, parts[group]["passed"], "validated", flush=True)
        except (ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError) as error:
            failures[group] = str(error)
            print(group, error, file=sys.stderr, flush=True)
    if failures:
        c.write(root / "failures.json", failures)
        raise ValueError(f"failed drivers {sorted(failures)} of {len(wanted)} planned inputs")
    result = c.combine(parts, wanted, not (fresh or pilot))
    c.same(spec["files"], c.inputs(), "source edit during campaign")
    c.write(root / "report.json", result)
    print(seal(root), flush=True)


if __name__ == "__main__":
    action, folder, *flags = sys.argv[1:]
    fresh, pilot = "--seed" in flags, "--point" in flags
    same([action, *flags], ["reports", *settings(fresh, pilot)], "validation arguments")
    source = canonical(Path.cwd())
    script = canonical(source / CAMPAIGN)
    same(digest(script), SCRIPT, "campaign version")
    sys.path.insert(0, str(script.parent))
    import framework_campaign
    require(framework_campaign.ROOT == source and Path(framework_campaign.__file__) == script,
            "wrong campaign origin")
    reports(framework_campaign, canonical(folder), fresh, pilot)
