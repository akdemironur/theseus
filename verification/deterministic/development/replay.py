"""Private per-case construction and read-only validation of all replay receipts."""
from functools import lru_cache
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

import catalog as c
import matching
import open_stack as stack
import framework_replay as replay
from checkpoints import publish
from predecessor import canonical, digest, read, require, same


def toolchain():
    # Get the project's package roots from Lake, never append an ambient LEAN_PATH.
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    roots = [str(canonical(p)) for p in replay.environment()["LEAN_PATH"].split(os.pathsep)]
    project = str(c.ROOT / c.PREBUILT)
    require(roots.count(project) == 1 and len(roots) == len(set(roots)), "ambiguous package roots")
    roots.remove(project)
    require(all((p == str(prefix / "lib/lean") or
                 Path(p).is_relative_to(c.ROOT / ".lake/packages")) for p in roots),
            "unexpected external root")
    clang = shutil.which(os.environ.get("CLANGXX", "clang++-22"))
    require(clang is not None, "missing clang++-22 (set CLANGXX to a Clang 22 executable)")
    version = subprocess.check_output([clang, "--version"], text=True).splitlines()[0]
    require(re.search(r"\bclang version 22\.", version), "expected Clang 22")
    clang = os.path.abspath(clang)
    tools = dict(lean=prefix / "bin/lean", checker=prefix / "bin/leanchecker",
                 lake=prefix / "bin/lake", clang=Path(clang), importer=c.ROOT / c.BINARY)
    return dict(roots=roots, tools={k: dict(path=str(v), sha256=digest(v.resolve()))
                                   for k, v in tools.items()})


def support(case):
    return sorted(n for n, d in case["graph"].items() if not d["compile"])


def support_paths(mod):
    path = Path(c.PREBUILT) / c.obj(mod)
    return [str(path), str(path.with_suffix(".trace"))]


def support_pins(plan):
    paths = {p for case in plan["cases"].values() for name in support(case)
             for p in support_paths(name)}
    return {p: digest(canonical(c.ROOT / p)) for p in sorted(paths)}


def stage(work, plan, pins):
    for name in support(plan):
        src = support_paths(name)[0]
        dest = work / stack.location(plan, name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        require(not dest.exists(), f"object exists before staging {dest}")
        shutil.copyfile(src, dest)
        require(digest(dest) == pins[src], f"changed support {name}")
    for name in plan["order"]:
        (work / stack.location(plan, name)).parent.mkdir(parents=True, exist_ok=True)


def env(work, system):
    require(os.pathsep not in str(work), "separator in object path")
    tools = system["tools"]
    path = [str(Path(tools["lean"]["path"]).parent), "/usr/bin", "/bin"]
    if sys.platform == "darwin":
        path.append("/sbin")  # System sha256sum used by the native importer.
    return dict(LEAN_PATH=os.pathsep.join([str(work), *system["roots"]]),
                LEAN_NUM_THREADS="1", CLANGXX=tools["clang"]["path"],
                PATH=os.pathsep.join(path),
                LANG="C.UTF-8", TZ="UTC")


def commands(folder, case, system, fresh):
    tools = system["tools"]
    objects, translations = folder / "objects", folder / "translations"
    lean = [tools["lean"]["path"], "-j1"]
    checker = tools["checker"]["path"]
    if support(case):
        yield "support", [*lean, "--run", c.HASHES, str(stack.shared(objects, case)), *support(case)], None
    for name in case["order"]:
        desc = case["graph"][name]
        base, path = desc["base"], desc["path"]
        if name in case["native"]:
            base = str(translations)
            path = str(translations / path)
            unit = case["native"][name]
            if stack.active(case) and name == "OpenEntry":
                yield "project-OpenEntry", [*lean, "--run", stack.PROJECT], path
            else:
                argv = [tools["importer"]["path"], "import", unit["files"][0], path,
                        "--name", unit["definition"], *unit["flags"]]
                yield "write-" + name, [*argv, "--write"], path
                yield "read-" + name, argv, path
        out = str(objects / stack.location(case, name))
        yield "compile-" + name, [*lean, "-R", base, "-o", out, path], out
    yield "objects", [*lean, "--run", c.INSPECTOR, *sorted(case["graph"])], None
    yield "closure", [*lean, "--run", c.INSPECTOR, "--closure", case["root"]], None
    yield "replay", [checker, "-v", *case["order"]], None
    if fresh:
        yield "fresh", [checker, "--fresh", "-v", case["root"]], None


def environments(folder, case, system, fresh):
    work = folder / "objects"
    default = env(work, system)
    if not stack.active(case):
        return default
    stack.check_plan(case)
    return {tag: stack.worker(work, case, system, tag, default)
            for tag, _, _ in commands(folder, case, system, fresh)}


def execute(folder, case, system, pins, limits):
    work = folder / "objects"
    work.mkdir()
    (folder / "translations").mkdir()
    stage(work, case, pins)
    workers = environments(folder, case, system, limits.fresh)
    publish(folder / "environment.json", workers)
    if stack.active(case):
        # Earlier stages may have left objects on a later role's search path.
        # stage precreates all output directories, but only support is ready.
        ready = {stack.location(case, n) for n in support(case)}
        layout = {stack.location(case, n) for n in case["order"]}
    for tag, argv, output in commands(folder, case, system, limits.fresh):
        before = digest(Path(output)) if tag.startswith("read-") else None
        require(not output or before or not Path(output).exists(), f"preexisting output {output}")
        entries = []
        try:
            worker = workers[tag] if stack.active(case) else workers
            log = folder / f"{tag}.log"
            if stack.active(case):
                exact_dir(work, ready, planned=layout)
            lines = replay.invoke(log, argv, worker, limits, entries)
            if tag == "project-OpenEntry":
                stack.projection(log, Path(output), write=True)
            if stack.active(case) and tag.startswith(("read-", "write-")):
                stack.check_native(Path(output), tag.split("-", 1)[1])
            if tag == "support":
                verify_support(lines, case, folder, pins)
            if tag.startswith("compile-"):
                verify_compile(tag, lines)
                if stack.active(case):
                    stack.compile_output(tag, lines, folder)
                    ready.add(stack.location(case, tag.removeprefix("compile-")))
        finally:
            if entries:
                after = digest(Path(output)) if output and Path(output).is_file() else None
                publish(folder / f"{tag}.json", dict(entries[0], before=before, after=after))


def exact_dir(directory, paths, *, planned=()):
    """Reject unregistered objects, extra directories, links and non-regular files."""
    expected = {Path(p) for p in paths}
    require(directory.is_dir() and not directory.is_symlink(), f"missing or indirect {directory}")
    dirs = {d for p in (*expected, *planned) for d in p.parents if d != Path(".")}
    for path in directory.rglob("*"):
        rel = path.relative_to(directory)
        require(not path.is_symlink() and (
            (path.is_file() and rel in expected) or (path.is_dir() and rel in dirs)),
            f"unregistered artifact {path}")
    for path in expected:
        require((directory / path).is_file(), f"missing artifact {directory / path}")


def verify_compile(tag, lines):
    require(not any(("declaration uses" in line and "sorry" in line) or "sorryAx" in line
                    for line in lines),
            f"unfinished proof in {tag}")
    matching.check(tag, lines)


def verify_support(lines, case, folder, pins):
    expected = []
    for name in support(case):
        obj, trace = support_paths(name)
        path = case["graph"][name]["path"]
        data = read(Path(trace))
        require(not data["synthetic"] and len(data["outputs"]["o"]) == 1,
                f"unsupported Lake object format {name}")
        fields = dict(data["inputs"])
        require(f"Module.name: {name}" in fields, f"mismatched Lake module {name}")
        src = fields[str(c.ROOT / path)]
        artifact = data["outputs"]["o"][0]
        require(artifact.endswith(".olean"), f"unexpected support kind {name}")
        expected.append(f"{name}\t{src}\t{artifact.removesuffix('.olean')}")
        require(digest(folder / "objects" / stack.location(case, name)) == pins[obj],
                f"support changed during case {name}")
    same(lines, expected, "Lake source/object hashes")


def verify_native(unit, path, sources):
    text = path.read_text()
    decl = f"def {unit['definition']} : Theseus.Program :=\n"
    require(text.count(decl) == 1, f"unexpected native definition {path}")
    sidecar = "--declarations" in unit["flags"]
    if sidecar or "--link" in unit["flags"]:
        require(text.count(f"def {unit['definition']}_declarations :") == int(sidecar),
                f"unexpected declaration map count {path}")
        inputs = re.findall(r"^-- (\S+) SHA256 ([0-9a-f]{64})$", text, re.M)
        inputs = [(p, h) for p, h in inputs if p != "Declarations"]
        wanted = [(p, sources[p]) for p in unit["files"]]
        same(inputs, wanted, f"native include order in {path}")
    else:
        same(re.findall(r"^-- Source SHA256 ([0-9a-f]{64})$", text, re.M),
             [sources[unit["files"][0]]], f"source in {path}")


def graph(lines, objects, case):
    # ReplayInventory reads imports from each actual object, including qualified names.
    seen = {}
    for line in lines:
        name, path, size, imports = line.split("\t")
        require(name in case["graph"] and name not in seen and Path(path) == objects / stack.location(case, name),
                f"unknown, duplicate or shadowed module {name}")
        deps = imports.split()
        expected = case["graph"][name]["imports"]
        same([m for m in deps if m != "Init"], [m for m in expected if m != "Init"],
             f"actual imports of {name}")
        seen[name] = dict(constants=int(size), imports=deps)
    same(sorted(seen), sorted(case["graph"]), "object coverage")
    return seen


@lru_cache(maxsize=None)
def hash_unchanged(path, inode, size, mtime_ns, ctime_ns):
    # Do not repeatedly read a package shared by several scopes in one invocation.
    return digest(path)


def closure(lines, work, roots, case):
    paths, external = {}, {}
    for line in lines:
        name, path = line.split("\t")
        require(name not in paths, f"duplicate closure entry {name}")
        path = canonical(path)
        paths[name] = str(path)
        if name in case["graph"]:
            require(path == work / stack.location(case, name), f"shadowed closure entry {name}")
        else:
            require(name.split(".")[0] in c.EXTERNAL and
                    any(path == Path(r) / c.obj(name) for r in roots), f"unknown import {path}")
            for part in (path, Path(str(path)+".private"), Path(str(path)+".server"),
                         path.with_suffix(".ir")):
                if part == path or part.exists():
                    s = part.stat()
                    external[str(part)] = hash_unchanged(part, s.st_ino, s.st_size,
                                                         s.st_mtime_ns, s.st_ctime_ns)
    missing = set(case["graph"]) - set(paths)
    require(not missing, f"unreachable expected modules {sorted(missing)}")
    return dict(paths=paths, external=external)


def verify(folder, case, context, *, native_origins=None):
    # Only caller-reconstructed source closures may override one native unit.
    if native_origins is None:
        native_origins = {}
    for m, stamps in native_origins.items():
        same(list(stamps), case["native"][m]["files"], "per-module native sources")
    system = context["system"]
    work = folder / "objects"
    exact_dir(work, [stack.location(case, name) for name in case["graph"]])
    exact_dir(folder / "translations", [m + ".lean" for m in case["native"]])
    workers = environments(folder, case, system, context["limits"]["fresh"])
    same(read(folder / "environment.json"), workers, "worker environment")
    files = {"translations", "objects", "environment.json"}
    report = dict(stages=[], fresh=context["limits"]["fresh"])
    for tag, argv, output in commands(folder, case, system, report["fresh"]):
        log = folder / f"{tag}.log"
        files.update([log.name, f"{tag}.json"])
        row = read(folder / f"{tag}.json")
        same(row["command"], argv, f"{tag} command")
        require(row["status"] == 0 and "limit" not in row and row["log"] == log.name
                and row["log_sha256"] == digest(log) and row["wall_s"] > 0 and row["peak_kib"] > 0,
                f"failed or changed {tag}")
        actual = digest(Path(output)) if output else None
        require(row["after"] == actual and row["before"] ==
                (actual if tag.startswith("read-") else None), f"stale output of {tag}")
        lines = log.read_text().splitlines()
        if tag == "support":
            verify_support(lines, case, folder, context["pins"])
        elif tag.startswith("compile-"):
            verify_compile(tag, lines)
            if stack.active(case):
                rows = stack.compile_output(tag, lines, folder)
                if rows is not None:
                    report["stack"] = rows
        elif tag == "project-OpenEntry":
            stack.projection(log, Path(output))
        elif tag.startswith(("read-", "write-")):
            if stack.active(case):
                stack.check_native(Path(output), tag.split("-", 1)[1])
            unit = case["native"][tag.split("-", 1)[1]]
            same(lines, [f"Checked {unit['files'][0]} as {unit['definition']} in {output}"],
                 "native acknowledgement")
            sources = native_origins.get(tag.split("-", 1)[1], context["files"])
            verify_native(unit, Path(output), sources)
        elif tag == "objects":
            report["graph"] = graph(lines, work, case)
        elif tag == "closure":
            report["closure"] = closure(lines, work, system["roots"], case)
        elif tag == "replay":
            replay.replay_outputs(lines, case["order"])
            report["checked"] = case["order"]
        elif tag == "fresh":
            same(lines, [f"replaying {case['root']} with --fresh"], "fresh acknowledgement")
        report["stages"].append(row)
    same(sorted(p.name for p in folder.iterdir()), sorted(files), "trial inventory")
    return report
