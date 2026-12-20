"""Prepare one measured search-path lookup, replay isolated cases, then validate full roots."""
from pathlib import Path
import os
import shutil
import subprocess
from time import monotonic

import framework_extension_parts as copies
import framework_replay_parts as parts
from checkpoints import publish
from dispatch import Task
from predecessor import digest, key, read, require, same


def identity(A, source):
    """Name the actual resolver and installed tools as well as the project snapshots."""
    prefix = Path(A.command(source, "lean", "--print-prefix")).resolve()
    tools = {}
    for name in [*A.TOOLS, "leanchecker", "cp", "sha256sum"]:
        which = Path(shutil.which(name, path=A.environment()["PATH"]))
        tools[name] = dict(path=str(which), target=str(which.resolve()), sha256=digest(which.resolve()))
    return dict(tools=tools, prefix=str(prefix), binaries=A.Tree().snapshot(prefix / "bin"),
                lean=A.Tree().snapshot(prefix / "lib/lean"))


def copy_source(A, original, dest, tree, state, writing):
    source = original / "current"
    if writing:
        subprocess.run(["cp", "-a", "--reflink=auto", "--", source, dest],
                       cwd=dest.parent, env=A.environment(), check=True)
    copies.isolated(dest)
    same(tree.snapshot(dest), state["builds"][0], "private build")
    same(tree.snapshot(dest, sources=True), state["sources"][0], "private sources")


def prepare(A, original, work, state, system, writing):
    """Read only from the original tree. A relocated clone must retain all build bytes."""
    src = work / "current"
    tree = A.Tree()
    copy_source(A, original, src, tree, state, writing)
    cmd = ["lake", "env", "printenv", "LEAN_PATH"]
    tmp = work / "tmp"
    env = dict(A.environment(), TMPDIR=str(tmp))
    log, err = work / "path.log", work / "path.err"
    if writing:
        tmp.mkdir()
        start = monotonic()
        with log.open("xb") as out, err.open("xb") as diagnostics:
            proc = subprocess.run(cmd, cwd=src, stdout=out, stderr=diagnostics, env=env, timeout=60)
        publish(work / "lookup.json", dict(wall_s=monotonic()-start, status=proc.returncode))
        same(tree.snapshot(src), state["builds"][0], "build drift during lookup")
    stats = read(work / "lookup.json")
    same(stats["status"], 0, "resolver status")
    require(0 < stats["wall_s"] and not err.read_bytes(), "invalid Lake lookup")
    copies.check_path(src, Path(system["prefix"]) / "lib/lean", log)
    return dict(command=cmd, timeout_s=60, env=env, cwd=str(src), stats=stats,
                lean_path=log.read_text().strip(), log=digest(log), stderr=digest(err))


def campaign(P, done, stage):
    """Same source selection and expected denominator as framework_accept_plan.replay."""
    fresh = stage.startswith("fresh-replay-")
    group = stage.removeprefix("fresh-").removeprefix("replay-")
    if group in P.SEEDS:
        require(not fresh, "unexpected seed in fresh replay")
        folder = P.legacy_run(done["proof-" + group])
        n = len(read(folder / "results.json"))
    else:
        require(group in P.GROUPS, "unknown campaign")
        parent = done["fresh" if fresh else "frozen"] / "campaign" / group
        folder = P.one_dir(parent)
        n = read(parent / "report.json")["passed"]
    return folder, n


def replay_reservation(family):
    # The same 16-family campaign can contain tiny inventory processes
    # and multi-GiB kernel reductions. The development Mini launch alone
    # peaked at 8,571,196 KiB. Account for the whole group and its parent.
    if family in ("mini", "framed"):
        return 10240
    if family == "history":
        return 8192
    if family in ("fifo", "list", "refarray"):
        return 4096
    return 3072


def replay_order(task):
    """Start costly reductions early. Reports always use original plan order."""
    family = task.inputs["selection"]["family"]
    return (family not in ("mini", "framed", "history"), family != "guard", -task.mib)


def case_task(reader, label, name, context):
    r = reader.r
    case = reader.plan[name]
    root = reader.root
    path = reader.expected["lean_path"]
    identity = dict(context=context, root=str(root), expected=reader.expected, selection=case,
                    files=r.files(root, case, reader.expected["kind"]), worker=digest(parts.ADAPTER))

    def verify(out):
        data = reader.checked(name, out)
        return dict(status=data["status"], case=name, modules=data["modules"], graph=key(data["graph"]),
                    report=digest(out / "summary.json"), evidence=key(data))

    return Task(f"{label}.{name}", identity, r.ROOT, lambda out: parts.command(root, name, out, path),
                verify, 540, replay_reservation(case["family"]))


def aggregate_receipt(A, src, label, done, out, lean_path):
    """Check the fresh process, closure and chosen representative in addition to the frozen plan."""
    r = parts.frozen(src)
    d = read(out / "summary.json")
    fresh = label == "fresh-aggregate"
    groups = A.plan.GROUPS if fresh else A.plan.REPLAY
    archives = [done[("fresh-" if fresh else "") + "replay-" + g] / "checked" for g in groups]
    inputs = [read(p / "summary.json") for p in archives]
    rows = [(i["kind"], Path(i["input"]), row) for i in inputs for row in i["rows"]]
    kind, root, row = min(rows, key=lambda x: (
        x[2]["family"] != "reference", x[0] != "framework", x[2]["family"], x[2]["point"], str(x[1])))
    same(d["representative"], dict(kind=kind, input=str(root), directory=row["directory"],
                                   family=row["family"], point=row["point"], modules=row["modules"],
                                   source_sha256=row["source_sha256"]), "fresh representative")
    for name, value in dict(schema=1, complete=True, failures=[], fresh=True, mode="fresh",
                            seconds=1800, rss_mib=0, threads=1, lean_path=lean_path,
                            script_sha256=parts.SCRIPT, inspector_sha256=parts.INSPECTOR,
                            manifest_sha256=digest(r.MANIFEST),
                            toolchain=(src/"lean-toolchain").read_text().strip()).items():
        same(d[name], value, name)
    imports = sorted({m for report in inputs for m in report["case_imports"]})
    same(d["case_imports"], imports, "fresh imports")
    for arm in ("launch", "framework"):
        same(d["coverage"][arm], r.coverage([x for k, _, x in rows if k == arm]), "fresh coverage")
    folder = out / "root"
    name = "GeneratedAudit"
    source = folder / (name + ".lean")
    obj = source.with_suffix(".olean")
    targets = sorted(set(imports + row["modules"]))
    same(source.read_text(), "".join(f"import {m}\n" for m in targets), "root source")
    same(d["root_source_sha256"], digest(source), "fresh source")
    same(d["root_olean_sha256"], digest(obj), "fresh object")
    cmds = [("compile", ["lean", "-j1", "-R", folder, "-o", obj, source]),
            ("closure", ["lean", "--run", r.INSPECTOR, "--closure", name]),
            ("fresh", ["leanchecker", "--fresh", "-v", name])]
    for step, (tag, command) in zip(d["stages"], cmds, strict=True):
        log = out / (tag + ".log")
        require(step["wall_s"] > 0 and step["peak_kib"] > 0, "missing replay timing")
        same(step, dict(status=0, command=list(map(str, command)), log=log.name,
                        log_sha256=digest(log), peak_kib=step["peak_kib"], wall_s=step["wall_s"]),
             "fresh child receipt")
    lines = (out / "closure.log").read_text().splitlines()
    paths = dict(s.split("\t") for s in lines)
    require(len(paths) == len(lines) and set(targets+[name]) <= set(paths), "short closure")
    same(d["closure"], sorted(paths), "fresh closure")
    local = set(row["modules"] + [name])
    same(sorted(f.stem for f in folder.glob("*.olean")), sorted(local), "unexpected staged module")
    bases = [(src / path).resolve() for path in lean_path.split(os.pathsep)]
    for mod, file in paths.items():
        if mod in local:
            continue
        found = (src / file).resolve(strict=True)
        relative = Path(*mod.split(".")).with_suffix(".olean")
        matches = [base / relative for base in bases if (base / relative).is_file()]
        require(matches and matches[0] == found, f"unresolved or shadowed import {mod}")
    for mod in row["modules"] + [name]:
        same(paths[mod], str(folder/(mod+".olean")), "fresh module shadowing")
        if mod != name:
            same(digest(Path(paths[mod])), row["files"][mod]["olean_sha256"], "fresh staged object")
    same((out/"fresh.log").read_text().splitlines(), ["replaying GeneratedAudit with --fresh"],
         "fresh kernel")
    return dict(report=digest(out / "summary.json"), closure=len(paths))
