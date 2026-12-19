"""Opt-in fixed, coalesced and native observations for the reviewed first round.

Only run on the committed, eligible transfer input. The check operation never
executes saved commands. Replaying a campaign requires a new output directory.
"""
import argparse
from collections import Counter
import json
import math
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "fuzz")]
import comparison_validation as V
import framework_evaluate as E
from framework_measure import digest, write
from comparison_validation import read, require, same

CASES = 39
NODES = 1_000_000
FUEL = 10_000
LIMIT = 240
VERSIONS = {"gcc": "15.2.0", "clang": "22.1.2"}
VARIANTS = [(cc, level) for cc in VERSIONS for level in ("-O0", "-O2")]


def inventory(text):
    lines = text.splitlines()
    require(lines and lines.pop() == "allocation boundary 0", "missing empty ownership boundary")
    ids, live, events = {}, set(), []
    for line in lines:
        match = re.fullmatch(r"allocation (acquire|release) ([1-9][0-9]*) single 1", line)
        require(match, f"unrecognized allocation event {line!r}")
        action, block = match.groups()
        if action == "acquire":
            require(block not in ids, f"repeated allocation {block}")
            ids[block] = len(ids)
            live.add(block)
        else:
            require(block in live, f"invalid release {block}")
            live.remove(block)
        events.append([action, ids[block]])
    require(not live, f"unreleased identities {sorted(live)}")
    return events


def prediction(base, c):
    spec = read(E.M.path(base, c["oracle"]))
    same(spec["allowed"], [c["answer"]], f"{c['id']} oracle")
    require(0 <= c["answer"] <= 255, "outside reviewed byte-valued profile")
    live, count = set(), 0
    events = spec["inventory"]
    require(isinstance(events, list), "expected allocation event list")
    for event in events:
        require(isinstance(event, list) and len(event) == 2 and type(event[1]) is int,
                f"invalid predicted event {event}")
        op, idx = event
        if op == "acquire":
            require(idx == count, f"invalid acquisition {event}")
            count += 1
            live.add(idx)
        else:
            require(op == "release" and idx in live, f"invalid release {event}")
            live.remove(idx)
    require(not live, f"predicted leak {c['id']}")
    return spec


def freeze(path):
    src = path / "sources"
    same(E.manifest(src), read(path / "freeze.json"), "source freeze")
    engine = read(path / "engine.json")
    same(digest(E.CLI), engine["cli"], "frozen importer")
    same(digest(Path(E.__file__)), engine["driver"], "frozen evaluator")
    for name, value in engine["helpers"].items():
        same(digest(E.M.path(ROOT / "scripts", name)), value, name)
    meta = read(src / "cases.json")
    require(len(meta["cases"]) == CASES, "incomplete first-round denominator")
    for c in meta["cases"]:
        prediction(src / c["id"], c)
        options(c)
    return meta


def options(c):
    # Main.lean handles --declarations only for import. Preserve the exact
    # executable filename, sibling headers, umbrella and link options.
    opts = ["--link", c["header"][2]]
    extra = c["program"][3:]
    flags = []
    while extra:
        opt, extra = extra[0], extra[1:]
        if opt == "--declarations":
            continue
        require(opt in ("--include", "--instantiate") and extra, f"unsupported execution option {opt}")
        opts.extend([opt, extra[0]])
        if opt == "--include":
            flags.append("-I" + extra[0])
        extra = extra[1:]
    return opts + [c["program"][2]], flags


def compilers():
    result = {}
    for name, exe in (("gcc", os.getenv("CXX", "g++")), ("clang", os.getenv("CLANGXX", "clang++-22"))):
        path = shutil.which(exe)
        require(path, f"missing compiler {exe}")
        # Keep the ++ driver name, including when it is a symlink.
        result[name] = str(Path(path).absolute())
    return result


def environment(tools):
    env = dict(os.environ, LEAN_NUM_THREADS="1", CXX=tools["gcc"], CLANGXX=tools["clang"], LC_ALL="C")
    for var in ("CPATH", "CPLUS_INCLUDE_PATH", "C_INCLUDE_PATH", "GCC_EXEC_PREFIX", "COMPILER_PATH"):
        env.pop(var, None)
    return env


def capture(cmd, cwd, tools):
    started = time.monotonic()
    expired = False
    try:
        proc = subprocess.Popen(cmd, cwd=cwd, env=environment(tools), start_new_session=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL)
    except OSError as exc:
        code, out, err = None, b"", str(exc).encode()
    else:
        try:
            out, err = proc.communicate(timeout=LIMIT)
        except subprocess.TimeoutExpired:
            expired = True
            os.killpg(proc.pid, signal.SIGKILL)
            out, err = proc.communicate()
        code = proc.returncode
    return dict(cmd=cmd, timeout=expired, returncode=code, wall_s=time.monotonic() - started,
                stdout=out.decode(errors="replace"), stderr=err.decode(errors="replace"))


def stage(path, cmd, tools, run):
    if run:
        write(path, capture(cmd, path.parent, tools))
    row = read(path)
    same(sorted(row), ["cmd", "returncode", "stderr", "stdout", "timeout", "wall_s"], path)
    same(row["cmd"], cmd, path)
    require(type(row["timeout"]) is bool and
            (row["returncode"] is None or type(row["returncode"]) is int) and
            type(row["wall_s"]) in (float, int) and math.isfinite(row["wall_s"]) and row["wall_s"] > 0 and
            all(isinstance(row[key], str) for key in ("stdout", "stderr")), f"invalid evidence {path}")
    return row


def toolchain(folder, tools, run):
    versions = {}
    for name, exe in tools.items():
        path = folder / (name + ".json")
        row = stage(path, [exe, "--version"], tools, run)
        require(not row["timeout"] and row["returncode"] == 0 and
                re.search(r"\b" + re.escape(VERSIONS[name]) + r"\b", row["stdout"]),
                f"expected {name} {VERSIONS[name]}, see {path}")
        versions[name] = dict(path=exe, version=row["stdout"].splitlines()[0],
                              binary=digest(Path(exe)), evidence=digest(path))
    return versions


def commands(c, tools):
    args, flags = options(c)
    cli = ["../../theseus", "--fuel", str(FUEL)]
    yield "fixed", [*cli, *args], None
    yield "allocations", [*cli, "--allocations", *args], None
    yield "search", [*cli, "--all", "--coalesce", "--nodes", str(NODES), *args], None
    for name, opt in VARIANTS:
        key = name + opt
        # Same integer-only native flags as fuzz/native.rs and examples/proofs.rs.
        yield key + "-build", [tools[name], "-std=c++20", opt, *flags, c["program"][2], "-o", key], None
        yield key, ["./" + key], key + "-build"


def classify(key, row, spec, fixed):
    rc = row["returncode"]
    out, err = row["stdout"], row["stderr"]
    if row["timeout"]:
        return "timeout"
    if rc is None:
        return "invocation failure"
    if rc < 0:
        return "signal"
    if key.endswith("-build"):
        return "compile failure" if rc else "pass"
    if key not in ("fixed", "search", "allocations"):
        if err or out:
            return "unexpected native output"
        return "pass" if rc in spec["allowed"] else "native disagreement"
    if rc:
        return {2: "unsupported", 3: "undefined behavior", 4: "fuel exhausted", 5: "terminate",
                6: "incomplete search", 7: "assertion"}.get(rc, "model failure")
    expected = [f"ok {v}" for v in spec["allowed"]]
    if key == "allocations":
        if fixed is None or fixed["returncode"] != 0 or out != fixed["stdout"]:
            return "allocation result mismatch"
        try:
            same(inventory(err), spec["inventory"], "ownership identity schedule")
        except ValueError as exc:
            return "allocation disagreement: " + str(exc)
        return "pass"
    if err:
        return "unexpected model diagnostics"
    if key == "fixed":
        return "pass" if out in [v + "\n" for v in expected] else "fixed disagreement"
    lines = out.splitlines()
    if lines[:1] != ["complete"]:
        return "missing coverage"
    return "pass" if sorted(lines[1:]) == sorted(expected) else "search disagreement"


def assess(folder, base, c, tools, run):
    spec = prediction(base, c)
    if run:
        folder.mkdir()
    files = {}
    for file in sorted(base.rglob("*")):
        if file.suffix not in E.CPP:
            continue
        dest = folder / file.relative_to(base)
        if run:
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(file, dest)
        require(not dest.is_symlink() and dest.read_bytes() == file.read_bytes(), f"changed input {dest}")
        files[str(file.relative_to(base))] = digest(file)
    raw, results = {}, {}
    products = set(files)
    for key, cmd, prerequisite in commands(c, tools):
        if prerequisite and results[prerequisite]["status"] != "pass":
            results[key] = dict(status="blocked", blocked=prerequisite)
            continue
        path = folder / (key + ".json")
        products.add(path.name)
        row = stage(path, cmd, tools, run)
        raw[key] = row
        status = classify(key, row, spec, raw.get("fixed"))
        results[key] = dict(status=status, evidence=digest(path), returncode=row["returncode"],
                            wall_s=row["wall_s"], timeout=row["timeout"])
        if key.endswith("-build"):
            exe = folder / key.removesuffix("-build")
            if exe.is_file() and not exe.is_symlink() and exe.stat().st_size:
                products.add(exe.name)
                results[key]["artifact"] = digest(exe)
            elif status == "pass":
                results[key]["status"] = "missing binary"
    same(sorted(str(p.relative_to(folder)) for p in folder.rglob("*") if not p.is_dir()),
         sorted(products), f"unexpected products in {folder}")
    native = [raw[cc+opt]["returncode"] if cc+opt in raw else None for cc, opt in VARIANTS]
    failures = [k for k, v in results.items() if v["status"] != "pass"]
    if not failures:
        # Cross-check with the same validator as the development campaigns.
        record = dict(fixed=raw["fixed"]["stdout"], search=raw["search"]["stdout"],
                      search_status=raw["search"]["returncode"], diagnostics=raw["search"]["stderr"],
                      fuel=FUEL, coalesced=True, nodes=NODES, native=native)
        V.observations(record, spec["allowed"], nodes=NODES, fuel=FUEL, coalesced=True)
    return dict(case=c["id"], family=c["family"], shape=c["shape"], inputs=files,
                oracle=digest(base / c["oracle"]), allowed=spec["allowed"], inventory=spec["inventory"],
                stages=results, native=native, complete=not failures, failures=failures,
                fixed=raw["fixed"]["stdout"], search=raw["search"]["stdout"],
                allocations=raw["allocations"]["stderr"])


def campaign(frozen, folder, run):
    require(frozen != folder and frozen not in folder.parents and folder not in frozen.parents,
            "keep the input freeze and observations separate")
    meta = freeze(frozen)
    tools = compilers()
    archive = folder / "archive"
    binary = folder / "theseus"
    work = folder / "cases"
    if run:
        folder.mkdir()
        work.mkdir()
        shutil.copytree(frozen, archive)
        shutil.copy2(E.CLI, binary)
    require(binary.is_file() and not binary.is_symlink() and digest(binary) == digest(E.CLI), "changed CLI")
    for file in ("engine.json", "freeze.json"):
        same(digest(archive / file), digest(frozen / file), file)
    same(freeze(archive), meta, "archived cases")
    versions = toolchain(folder, tools, run)
    pins = dict(compilers=versions, cli=digest(binary), engine=digest(archive / "engine.json"),
                manifest=digest(archive / "freeze.json"), driver=digest(Path(__file__)),
                validator=digest(Path(V.__file__)), options=dict(coalesced=True, fuel=FUEL, nodes=NODES,
                timeout_s=LIMIT, threads=1, std="c++20", variants=[cc + opt for cc, opt in VARIANTS]))
    if run:
        write(folder / "pins.json", pins)
    same(read(folder / "pins.json"), pins, "observation pins")
    records = []
    for c in meta["cases"]:
        records.append(assess(work / c["id"], archive / "sources" / c["id"], c, tools, run))
    same(sorted(p.name for p in work.iterdir()), sorted(c["id"] for c in meta["cases"]), "case ledger")
    same(freeze(frozen), meta, "original inputs")
    same(freeze(archive), meta, "archived inputs")
    same(toolchain(folder, tools, False), versions, "compiler pins")
    same(digest(binary), pins["cli"], "tested CLI")
    report = dict(round=meta["round"], planned=len(records), complete=sum(r["complete"] for r in records),
                  fixed=sum(r["stages"]["fixed"]["status"] == "pass" for r in records),
                  inventory=sum(r["stages"]["allocations"]["status"] == "pass" for r in records),
                  complete_searches=sum(r["stages"]["search"]["status"] == "pass" for r in records),
                  native=sum(r["stages"][cc+opt]["status"] == "pass" for r in records for cc, opt in VARIANTS),
                  failed_cases=[r["case"] for r in records if not r["complete"]],
                  outcomes=dict(Counter(s["status"] for r in records for s in r["stages"].values())),
                  pins=digest(folder / "pins.json"), records=records)
    if run:
        write(folder / "summary.json", report)
    same(read(folder / "summary.json"), report, "observation report")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["run", "check"])
    parser.add_argument("frozen", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    report = campaign(args.frozen.resolve(), args.report.resolve(), args.action == "run")
    print(json.dumps({k: v for k, v in report.items() if k != "records"}, sort_keys=True))
    if report["complete"] != CASES:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
