"""Write, read back and compile five public header versions in an external directory.

python3 -IB verification/deterministic/maintenance/history.py REFERENCE OUTPUT
REFERENCE supplies only the two existing A/B translations. OUTPUT must be new.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from envelope import ROOT, closure, pair, require
import edits


DTOR = "  ~OwnerCell() noexcept { delete ptr; }"
GET = "  int* get() const noexcept { return ptr; }"
TEMPLATE = "template<class Iterator, class T>\nint hit_count("
STEPS = {
    "HistBind": ("A", "A", [("T key) {", "T needle) {"), ("*it == key", "*it == needle")]),
    # Consume the blank after the body so that instances() does not also move.
    "HistMove": ("A", "HistBind", [(TEMPLATE, "\n" + TEMPLATE),
                                  ("}\n\n// Materialize", "}\n// Materialize")]),
    "HistCompare": ("A", "HistMove", [("return address != end.address;", "return address == end.address;")]),
    "HistLayout": ("B", "B", [(DTOR + "\n\n" + GET, GET + "\n\n" + DTOR)]),
    "HistDrop": ("B", "HistLayout", [(DTOR, "  ~OwnerCell() noexcept {}")]),
}


def project_files():
    files = [pair.BIN, pair.HERE / "generate.py", pair.HERE / "edits.py",
             HERE.relative_to(ROOT) / "envelope.py", Path(__file__).resolve().relative_to(ROOT),
             "lean-toolchain", "lake-manifest.json", "Theseus/Declarations.lean",
             ".lake/build/lib/lean/Theseus/Declarations.olean"]
    return {str(f): pair.digest(ROOT / f) for f in files}


def versions():
    """Derive each delta on its immediate predecessor, never the other branch."""
    versions = {s: closure(pair.UNITS[s], ROOT)["files"] for s in ("A", "B")}
    for name, (side, previous, substitutions) in STEPS.items():
        files = versions[previous].copy()
        target = str(pair.SRC / edits.EDITS[side][0])
        for old, new in substitutions:
            require(files[target].count(old) == 1, "ambiguous edit " + name)
            files[target] = files[target].replace(old, new)
        versions[name] = files
    return versions


def program(name):
    return "Pair." + name[0].lower() + name[1:]


def commands(out, name):
    side, previous, _ = STEPS[name]
    src, obj = pair.translation(out, name), out / "oleans" / (name + ".olean")
    unit = pair.UNITS[side]

    def native(stem):
        cmd = unit.command(pair.translation(out, stem))
        cmd[0] = str(ROOT / pair.BIN)
        cmd[cmd.index("--name") + 1] = program(stem)
        return cmd

    yield "write", [*native(name), "--write"], out / name, src
    yield "read", native(name), out / name, src
    if previous in STEPS:
        # Same program name, output and flags as the preceding successful read.
        # The only effective input difference is this step's source edit.
        yield "stale", native(previous), out / name, pair.translation(out, previous)
    yield "lean", ["lean", "-j1", "-DElab.async=false", "-R", str(src.parent),
                   "-o", str(obj), str(src)], ROOT, obj


def search_path(out, env):
    argv = ["lake", "env", "printenv", "LEAN_PATH"]
    log = out / "logs/path"
    log.mkdir()
    started = time.time_ns()
    before = time.monotonic_ns()
    p = subprocess.run(argv, env=env, cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True)
    elapsed = time.monotonic_ns() - before
    for stream in ("stdout", "stderr"):
        (log / stream).write_bytes(getattr(p, stream))
    pair.write_json(log / "command.json", dict(argv=argv, cwd=str(ROOT), environment=env, start_ns=started,
                    elapsed_ns=elapsed, exit=p.returncode, stdout=pair.digest(log / "stdout"),
                    stderr=pair.digest(log / "stderr")))
    require(p.returncode == 0 and not p.stderr, "Lake path lookup failed")
    search = p.stdout.decode().strip()
    roots = [Path(p) for p in search.split(os.pathsep)]
    require(all(r.is_absolute() and r.is_dir() for r in roots), "invalid Lean support path")
    require([r for r in roots if (r / "Theseus/Declarations.olean").exists()] ==
            [ROOT / ".lake/build/lib/lean"], "shadowed declarations")
    require(not any((r / (name + ".olean")).exists() for r in roots for name in STEPS),
            "history object already visible")
    return search


def run(ref, out):
    require(not out.is_relative_to(ROOT) and not out.is_relative_to(ref), "use a new external directory")
    os.chdir(ROOT)
    env = {k: os.environ[k] for k in ("HOME", "PATH", "ELAN_HOME") if k in os.environ}
    env.update(LEAN_NUM_THREADS="1", CLANGXX="/usr/bin/clang++-22", LC_ALL="C.UTF-8", TMPDIR=str(out / "tmp"))
    os.environ.clear()
    os.environ.update(env)
    out.mkdir(mode=0o700)
    for sub in ("logs", "tmp", "lean", "oleans"):
        (out / sub).mkdir()
    pins, files = project_files(), versions()
    refs = {s: pair.digest(pair.translation(ref, s)) for s in ("A", "B")}
    search = search_path(out, env)
    rows = {}
    for name, (side, previous, _) in STEPS.items():
        unit, work = pair.UNITS[side], out / name
        edits.copy_project(work, unit.sources())
        for path, contents in files[name].items():
            (work / path).write_bytes(contents.encode())
        effective = closure(unit, work)
        require(effective["files"] == files[name], "unexpected source bytes")
        ids = {}
        for stage, cmd, cwd, dest in commands(out, name):
            label = name + "-" + stage
            edits.run(out, label, cmd, cwd, search, dest, reject=stage == "stale")
            ids[label] = pair.digest(out / "logs" / label / "command.json")
        require(effective == closure(unit, work), "inputs changed during import")
        rows[name] = dict(previous=previous, side=side, program=program(name), inputs=effective,
                          module=pair.digest(pair.translation(out, name)),
                          object=pair.digest(out / "oleans" / (name + ".olean")), commands=ids)
    require((pins, files) == (project_files(), versions()), "driver or project drift")
    require(all(pair.digest(pair.translation(ref, s)) == refs[s] for s in refs), "reference drift")
    pair.write_json(out / "history.json", dict(schema="theseus.history/1", pins=pins, reference=refs,
                    environment=env, path=search, lookup=pair.digest(out / "logs/path/command.json"),
                    sequence=list(STEPS), versions=rows))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("reference", type=Path)
    cli.add_argument("output", type=Path)
    a = cli.parse_args()
    try:
        run(a.reference.resolve(), a.output.resolve())
    except (ValueError, KeyError, OSError) as e:
        sys.exit(f"history generation failed: {e}")
