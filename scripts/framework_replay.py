"""Opt-in kernel replay for completed proof campaigns. Run from the checkout root."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic, sleep


ROOT = Path.cwd()
INSPECTOR = Path(__file__).with_name("ReplayInventory.lean").resolve()
MANIFEST = ROOT / "verification/draws.tsv"
SCALARS = ("reference", "branch", "framed", "loop")
PROVIDER = ("ImplementationInput RecoverContracts RecoverActivated RecoverLifecycle RecoverProvider "
            "CutScope CutMode CutThrough CutRoute CutApi CutImplementation BodyAudit")
# Positive modules only. A failed control must not leave an additional object.
TARGETS = {
    **{f: "Program Body Caller Facts Link Witness Audit" for f in SCALARS},
    "guard": "Program Use Trace CutOpen Link Witness LegacyData Comparison Audit",
    "reverse": "Program Body Use Linked Witness Audit LinkAudit Comparison",
    "queue": "Program Use Linked Witness Audit",
    "ring": "Program Use Linked Witness Audit",
    "unique": "Program Open Link Witness Checks",
    "list": "Program Open Link Witness Checks",
    "history": "Program Caller Link Witness Audit",
    "mini": "Program Caller Link Witness Audit",
    "dynamic": "Program Arguments Caller Link Witness Audit",
    "refarray": "Program Arguments Caller Link Witness Audit",
    "search": "Program Caller Link Witness Audit Final",
    "fifo": "Program FifoContract FifoOpen FifoUse Link Witness Audit",
}
TARGETS["loop"] += " Increment"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    require(path.is_file() and not path.is_symlink(), f"missing or indirect input {path}")
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    def unique(fields):
        values = dict(fields)
        require(len(fields) == len(values), f"duplicate field in {path}")
        return values

    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def write(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")
    tmp.replace(path)


def environment():
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], env=env, text=True, timeout=60).strip()
    require(env["LEAN_PATH"], "empty project search path")
    return env


def invoke(log, cmd, env, args, stages):
    """Measure a single child, including kernel replay failures and timeouts."""
    started = monotonic()
    timed = dict(log=log.name, command=list(map(str, cmd)))
    stages.append(timed)
    with log.open("xb") as out:
        child = subprocess.Popen(cmd, env=env, stdout=out, stderr=subprocess.STDOUT,
                                 pass_fds=getattr(args, "pass_fds", ()))
        try:
            while True:
                pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                if pid:
                    child.returncode = os.waitstatus_to_exitcode(status)
                    break
                if monotonic() - started > args.seconds:
                    timed["limit"] = "time"
                if args.rss_mib and sys.platform != "darwin":
                    try:
                        resident = Path(f"/proc/{child.pid}/statm").read_text().split()
                    except (FileNotFoundError, ProcessLookupError):
                        resident = []
                    if resident and int(resident[1]) * os.sysconf("SC_PAGESIZE") > args.rss_mib * 2**20:
                        timed["limit"] = "rss"
                if "limit" in timed:
                    child.kill()
                sleep(0.025)
        finally:
            if child.returncode is None:
                child.kill()
                child.wait()
    peak = usage.ru_maxrss
    if sys.platform == "darwin":
        # On macOS wait4 reports the peak in bytes and /proc is unavailable.
        peak = (peak + 1023) // 1024
        if args.rss_mib and peak > args.rss_mib * 1024:
            timed.setdefault("limit", "rss")
    timed.update(status=child.returncode, wall_s=monotonic() - started, peak_kib=peak,
                 log_sha256=digest(log))
    require(not child.returncode and "limit" not in timed,
            f"{log}: exit {child.returncode}, {timed.get('limit', 'check failed')}")
    return log.read_text().splitlines()


def case_plan(folder):
    """Reconcile one driver plan with its outputs before touching any kernel inputs."""
    launch = (folder / "inputs.json").is_file()
    index = folder / ("inputs.json" if launch else "summary.json")
    meta = read(index)
    planned = meta if launch else meta["planned"]
    require(planned, "empty plan")
    if launch:
        results = read(folder / "results.json")
        require(len(results) == len(planned), "missing campaign results")
    names = {p.name for p in folder.iterdir() if p.name[0].isdigit() and p.is_dir()}
    jobs = []
    for i, item in enumerate(planned):
        if launch:
            kind, point, case = item
            if kind == "edge":
                point = f"edge-{point}"
        elif isinstance(item, dict):
            case, point = item["case"], item["point"]
        else:
            case, point = item[:2]
        family = case["family"]
        require(family in TARGETS, f"no module inventory for {family}")
        name = f"{i:03d}"
        if name not in names:
            name += "-" + family
        if launch:
            require(read(folder / name / "manifest.json") == results[i], f"{name}: conflicting manifests")
        jobs.append(dict(directory=name, case=case, family=family, point=point))
    known = {j["directory"] for j in jobs}
    require(not names - known, f"unplanned directories {names - known}")
    header = dict(kind="launch" if launch else "framework", input=str(folder),
                  input_sha256=digest(index), planned=len(jobs))
    if launch:
        header["results_sha256"] = digest(folder / "results.json")
    return header, jobs


def files(root, row, kind):
    """Require an exact family-specific set including support and the independent witness."""
    family = row["family"]
    base = root / row["directory"]
    require(not base.is_symlink(), f"indirect case {base}")
    if kind == "launch":
        record = base / "manifest.json"
        expected = "Client Audit"
        if family not in SCALARS and family != "guard":
            expected += " " + family.capitalize() + "Open"
        groups = [(base / "after", expected)]
        if family == "guard":
            groups.append((root / "new", "GuardFamily"))
    else:
        record = base / ("selection.json" if (base / "selection.json").exists() else "result.json")
        groups = [(base, TARGETS[family])]
        if family == "guard":
            groups.append((root / "provider", PROVIDER))
    result = read(record)
    require("error" not in result and result["stage"] in ("pass", "complete"),
            f"failed input record {record}")
    if kind == "launch":
        require(result["after"] == "pass", "no positive after proof")
    point = result["point"]
    if result.get("kind") == "edge":
        point = f"edge-{point}"
    require((result["case"], point) == (row["case"], row["point"]), "record differs from plan")
    source = digest(base / "case.cpp")
    require(source == result.get("source_sha256", result.get("source", result.get("sha256"))),
            "C++ source differs from record")
    info = {}
    for directory, names in groups:
        evidence = result
        if directory == root / "provider":
            evidence = read(root / "summary.json")["provider"]
            require(evidence["stage"] == "pass", "guard support failed")
        require(not directory.is_symlink(), f"indirect module directory {directory}")
        present = {p.stem for p in directory.glob("*.olean")}
        require(present == set(names.split()), f"{directory}: unexpected or missing {present ^ set(names.split())}")
        for mod in names.split():
            src = directory / f"{mod}.lean"
            obj = src.with_suffix(".olean")
            require(mod not in info and not list(directory.glob(f"{mod}.olean.*")),
                    f"duplicate or split module {mod}")
            entry = dict(directory=str(directory.relative_to(root)), source_sha256=digest(src),
                         olean_sha256=digest(obj), bytes=obj.stat().st_size)
            if "artifacts" in result:
                require(all(result["artifacts"][p.name] == entry[k] for p, k in
                            [(src, "source_sha256"), (obj, "olean_sha256")]), f"changed {mod}")
            if mod in result.get("modules", {}):
                require(result["modules"][mod] == entry["source_sha256"], f"changed source {mod}")
            command = evidence.get("commands", {}).get(mod, {})
            for k in ("source_sha256", "olean_sha256"):
                if k in command:
                    require(command[k] == entry[k], f"changed {mod} {k}")
            info[mod] = entry
    return dict(source_sha256=source, record_sha256=digest(record), modules=sorted(info), files=info)


def stage(root, work, row, env):
    require(os.pathsep not in str(work), "separator in module path")
    for mod, entry in row["files"].items():
        target = work / f"{mod}.olean"
        shutil.copyfile(root / entry["directory"] / target.name, target)
        require(digest(target) == entry["olean_sha256"], f"input changed during staging: {mod}")
    return dict(env, LEAN_PATH=str(work) + os.pathsep + env["LEAN_PATH"])


def inventory(lines, work, modules):
    graph = {}
    for line in lines:
        mod, path, size, imports = line.split("\t")
        require(mod not in graph and Path(path) == work / f"{mod}.olean", f"shadowed {mod}")
        graph[mod] = dict(constants=int(size), imports=sorted(set(imports.split())))
    require(sorted(graph) == modules, "incomplete import inventory")
    external = sorted({m for data in graph.values() for m in data["imports"]} - set(modules))
    require(all(re.fullmatch(r"(?:Lean|Init|Std|Iris|Theseus)(?:\.[A-Za-z_][A-Za-z_0-9]*)*", m)
                for m in external), f"unexpected imports {external}")
    return graph, external


def replay_outputs(lines, modules):
    require(modules and Counter(lines) == Counter(f"replaying {m}" for m in modules),
            f"leanchecker output does not match the requested modules: {lines[:5]}")


def cases(args, env, report):
    root = args.run.resolve()
    header, plan = case_plan(root)
    jobs = [r for r in plan if not args.case or args.case == r["directory"]]
    require(jobs, "unknown case")
    report.update(header, selected=len(jobs), passed=0, rows=[], module_count=0, case_imports=[])
    for job in jobs:
        name = job["directory"]
        row = dict(job, status="failed", stages=[])
        report["rows"].append(row)
        try:
            row.update(files(root, job, header["kind"]))
            mods = row["modules"]
            with TemporaryDirectory(dir=args.out) as scratch:
                path = Path(scratch)
                local = stage(root, path, row, env)
                data = invoke(args.out / f"{name}.inventory.log", ["lean", "--run", INSPECTOR, *mods],
                              local, args, row["stages"])
                graph, imports = inventory(data, path, mods)
                row.update(graph=graph, external=imports)
                checked = invoke(args.out / f"{name}.kernel.log", ["leanchecker", "-v", *mods],
                                 local, args, row["stages"])
                replay_outputs(checked, mods)
            current = files(root, job, header["kind"])
            require(all(row[k] == v for k, v in current.items()), "changed after replay")
            row["status"] = "pass"
            report["passed"] += 1
            report["module_count"] += len(mods)
            report["case_imports"] = sorted(set(report["case_imports"]) | set(imports))
        except Exception as exc:
            row["error"] = str(exc)
            report["failures"].append(name)
        print(name, row["status"], row.get("error", ""), flush=True)
        write(args.out / "summary.json", report)
    require(case_plan(root) == (header, plan), "plan changed")
    report["complete"] = report["passed"] == len(plan)


def validated(output):
    """Reconcile a replay summary, original generation records, snapshots and checker logs."""
    summary = read(output / "summary.json")
    root = Path(summary["input"])
    header, plan = case_plan(root)
    require(summary["inspector_sha256"] == digest(INSPECTOR)
            and summary["toolchain"] == (ROOT / "lean-toolchain").read_text().strip(),
            "replay inspector or toolchain changed")
    require(summary["schema"] == 1 and summary["mode"] == "cases" and summary["complete"]
            and not summary["failures"] and summary["passed"] == summary["selected"] == len(plan),
            f"{output}: positive case report required")
    require(all(summary[k] == v for k, v in header.items()), f"{output}: campaign has changed")
    imports, count = set(), 0
    for job, row in zip(plan, summary["rows"], strict=True):
        name = job["directory"]
        current = files(root, job, header["kind"])
        require(row["status"] == "pass" and all(row[k] == v for k, v in {**job, **current}.items()),
                f"{name}: incomplete or changed inputs")
        mods = row["modules"]
        count += len(mods)
        inspect, kernel = row["stages"]
        for label, step in (("inventory", inspect), ("kernel", kernel)):
            log = output / f"{name}.{label}.log"
            require(step["status"] == 0 and "limit" not in step and step["log"] == log.name
                    and digest(log) == step["log_sha256"], f"inconsistent replay step {log}")
        require(inspect["command"] == ["lean", "--run", str(INSPECTOR), *mods],
                f"{name}: wrong inventory arguments")
        require(kernel["command"] == ["leanchecker", "-v", *mods], f"{name}: wrong checker arguments")
        replay_outputs((output / kernel["log"]).read_text().splitlines(), mods)
        lines = (output / inspect["log"]).read_text().splitlines()
        path = Path(lines[0].split("\t")[1]).parent
        graph, external = inventory(lines, path, mods)
        require(graph == row["graph"] and external == row["external"], f"{name}: wrong import graph")
        imports.update(external)
    require(summary["module_count"] == count and summary["case_imports"] == sorted(imports),
            f"{output}: incorrect replay totals")
    return summary


def coverage(entries):
    """Key by draw, never by source hash or normalized shape."""
    with MANIFEST.open() as fh:
        source = list(csv.DictReader(fh, delimiter="\t"))
    expected = {}
    for r in source:
        point = f"edge-{r['index']}" if r["kind"] == "edge" else f"{r['seed']}:{r['index']}"
        key = (r["family"], point)
        expected[key] = (r["source_sha256"], int(r["shape"]), int(r["n"]), int(r["k"]))
    require(len(source) == len(expected) == 309, "frozen denominator changed")
    actual = Counter()
    changed = []
    for row in entries:
        key = (row["family"], row["point"])
        actual[key] += 1
        c = row["case"]
        if key in expected and expected[key] != (row["source_sha256"], c["shape"], c["n"], c["k"]):
            changed.append(key)
    missing = sorted(set(expected) - set(actual))
    extra = sorted(set(actual) - set(expected))
    duplicates = sorted(k for k, n in actual.items() if n > 1)
    return dict(expected=len(expected), observed=len(entries), missing=missing, extra=extra,
                duplicates=duplicates, changed=changed, by_family=Counter(r["family"] for r in entries),
                full=not (missing or extra or duplicates or changed))


def fresh(args, env, report):
    imports = set()
    sources = []
    grouped = {"framework": [], "launch": []}
    report.update(reports=[], module_count=0, stages=[], fresh=False, manifest_sha256=digest(MANIFEST))
    for d in args.reports:
        data = validated(d)
        grouped[data["kind"]].extend(data["rows"])
        imports.update(data["case_imports"])
        for row in data["rows"]:
            sources.append((data["kind"], Path(data["input"]), row))
        report["reports"].append(dict(path=str(d.resolve()), sha256=digest(d / "summary.json"),
                                      kind=data["kind"], input=data["input"], count=data["passed"],
                                      modules=data["module_count"]))
        report["module_count"] += data["module_count"]
    report.update(case_imports=sorted(imports), passed=len(sources),
                  coverage={k: coverage(rows) for k, rows in grouped.items()})
    for kind, covered in report["coverage"].items():
        if getattr(args, "require_" + kind):
            require(covered["full"], f"{kind}: incomplete frozen coverage, see summary.json")
    # Different cases can assign different definitions to Campaign.program and
    # other constants. Import exactly one complete family member, never a mix.
    kind, root, row = min(sources, key=lambda x: (
        x[2]["family"] != "reference", x[0] != "framework", x[2]["family"], x[2]["point"], str(x[1])))
    report["representative"] = dict(kind=kind, input=str(root), directory=row["directory"],
                                    family=row["family"], point=row["point"], modules=row["modules"],
                                    source_sha256=row["source_sha256"])
    work = args.out / "root"
    work.mkdir()
    local = stage(root, work, row, env)
    name = "GeneratedAudit"
    src = work / f"{name}.lean"
    obj = src.with_suffix(".olean")
    targets = sorted(imports | set(row["modules"]))
    src.write_text("".join(f"import {m}\n" for m in targets))
    report["root_source_sha256"] = digest(src)
    stages = report["stages"]
    invoke(args.out / "compile.log", ["lean", "-j1", "-R", work, "-o", obj, src], local, args, stages)
    report["root_olean_sha256"] = digest(obj)
    lines = invoke(args.out / "closure.log", ["lean", "--run", INSPECTOR, "--closure", name],
                   local, args, stages)
    paths = dict(line.split("\t") for line in lines)
    require(len(lines) == len(paths) and set(targets + [name]) <= set(paths), "incomplete fresh imports")
    for mod in row["modules"] + [name]:
        require(Path(paths[mod]) == work / f"{mod}.olean", f"shadowed fresh module {mod}")
    report["closure"] = sorted(paths)
    if args.prepare_only:
        return
    lines = invoke(args.out / "fresh.log", ["leanchecker", "--fresh", "-v", name], local, args, stages)
    require(lines == [f"replaying {name} with --fresh"], "missing fresh acknowledgement")
    require(digest(obj) == report["root_olean_sha256"] and digest(src) == report["root_source_sha256"]
            and all(digest(work / f"{m}.olean") == f["olean_sha256"] for m, f in row["files"].items()),
            "fresh inputs changed")
    report.update(fresh=True, complete=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    modes = cli.add_subparsers(dest="mode", required=True)
    check = modes.add_parser("cases", help="replay every positive module, one case at a time")
    check.add_argument("run", type=Path)
    check.add_argument("--case", help="development only: one case directory name")
    aggregate = modes.add_parser("fresh", help="reconcile case reports and replay a generated root")
    for parser, timeout in ((check, 240), (aggregate, 1800)):
        parser.add_argument("out", type=Path, help="new output directory")
        parser.add_argument("--seconds", type=int, default=timeout, help="timeout per child process")
        parser.add_argument("--rss-mib", type=int, default=0, help="optional Linux RSS guard per process")
    aggregate.add_argument("reports", type=Path, nargs="+", help="output directories of the cases command")
    aggregate.add_argument("--require-framework", action="store_true", help="require all 309 new cases")
    aggregate.add_argument("--require-launch", action="store_true", help="require all 309 legacy cases")
    aggregate.add_argument("--prepare-only", action="store_true", help="build and inventory the root only")
    args = cli.parse_args()
    if args.seconds <= 0 or args.rss_mib < 0:
        cli.error("invalid replay limits")
    args.out = args.out.resolve()
    args.out.mkdir(parents=True)
    report = dict(schema=1, mode=args.mode, complete=False, failures=[], seconds=args.seconds,
                  rss_mib=args.rss_mib, threads=1)
    start = monotonic()
    try:
        env = environment()
        report.update(lean_path=env["LEAN_PATH"], toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                      script_sha256=digest(Path(__file__)), inspector_sha256=digest(INSPECTOR))
        (cases if args.mode == "cases" else fresh)(args, env, report)
    except Exception as exc:
        report["failures"].append(str(exc))
        print(exc, flush=True)
    finally:
        report["wall_s"] = monotonic() - start
        write(args.out / "summary.json", report)
    print(args.out / "summary.json", flush=True)
    if report["failures"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
