"""Remove one redundant include root in each public history. See flags.md."""
import argparse
from dataclasses import replace
import json
import os
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from history import ROOT, closure, edits, pair, program, require, versions
from history_check import digest, inventory, raw, read, record, same, translation

CASES = {"HistBind": "A", "HistLayout": "B"}
REMOVED = {"A": "examples/deterministic", "B": "examples/deterministic/b"}
HEADER = "-x c++ --target=x86_64-pc-linux-gnu -std=c++20 -pedantic-errors -ffp-contract=off -fno-color-diagnostics"
PHASES = ("stale", "write", "read")


def settings(out):
    """Select executables and project support from the installation, never from recorded commands."""
    same(raw(ROOT / "lean-toolchain").decode().strip(), "leanprover/lean4:v4.37.1", "toolchain")
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    prefix = (home / "toolchains/leanprover--lean4---v4.37.1").resolve(strict=True)
    lib, build = prefix / "lib/lean", ROOT / ".lake/build/lib/lean"
    roots = [ROOT / ".lake/packages" / d / ".lake/build/lib/lean" for d in ("Qq", "batteries", "iris/Iris")]
    roots += [build, lib]
    require(all(p.is_dir() for p in roots) and
            [p for p in roots if (p / "Theseus").exists() or (p / "Theseus.olean").exists()] == [build],
            "unexpected Theseus search roots")
    env = dict(LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, roots)),
               PATH=f"{prefix}/bin:/usr/bin", CLANGXX="/usr/bin/clang++-22", LC_ALL="C.UTF-8",
               TMPDIR=str(out / "tmp"), HOME=str(out / "home"))
    tools = [ROOT / pair.BIN, Path(sys.executable), Path(env["CLANGXX"])]
    for name in ("lean", "lake", "sha256sum"):
        path = Path("/usr/bin") / name if name == "sha256sum" else prefix / "bin" / name
        require(shutil.which(name, path=env["PATH"]) == str(path), "unexpected executable " + name)
        tools.append(path)
    tools += [build / "Theseus/Declarations.olean", build / "Theseus/Syntax.olean", lib / "Init.olean",
              lib / "libInit_shared.so", lib / "libLake_shared.so", lib / "libleanshared.so",
              *sorted(lib.glob("libleanshared_*.so"))]
    for soname in ("libLLVM.so.22.1", "libclang-cpp.so.22.1"):
        p = Path("/usr/lib/x86_64-linux-gnu") / soname
        if p.is_file():
            tools.append(p)
    binaries = {str(p): dict(resolved=str(p.resolve(strict=True)), sha256=pair.digest(p)) for p in tools}
    files = [Path(__file__), HERE / "history.py", HERE / "history_check.py", HERE / "envelope.py",
             ROOT / pair.HERE / "edits.py", ROOT / pair.HERE / "generate.py", ROOT / "lean-toolchain",
             ROOT / "lake-manifest.json", ROOT / "Theseus/Frontend/Header.lean", ROOT / "Theseus/Frontend/Import.lean"]
    return dict(environment=env, binaries=binaries, sources={str(p.relative_to(ROOT)): digest(raw(p)) for p in files})


def variant(name):
    unit = pair.UNITS[CASES[name]]
    same(str(pair.SRC / unit.roots[0]), REMOVED[CASES[name]], "unexpected include policy")
    return replace(unit, name=program(name), roots=unit.roots[1:])


def flag_line(side):
    suffix = " -Iexamples/deterministic/a" if side == "A" else ""
    return HEADER + " -I" + REMOVED[side] + suffix, HEADER + suffix


def originals(history, config):
    book = read(history / "history.json")
    same(book["schema"], "theseus.history/1", "history schema")
    same(book["pins"][str(pair.BIN)], config["binaries"][str(ROOT / pair.BIN)]["sha256"], "different importer")
    same(book["path"], config["environment"]["LEAN_PATH"], "different support roots")
    material, sources = {}, versions()
    for name, side in CASES.items():
        files = closure(pair.UNITS[side], history / name)
        same(files["files"], sources[name], "changed prior headers")
        src = pair.translation(history, name)
        translation(src, name, sources[name])
        before, after = flag_line(side)
        marker = ("-- Flags " + before + "\n").encode()
        old = raw(src)
        require(old.count(marker) == 1, "unexpected original flags")
        current = old.replace(marker, ("-- Flags " + after + "\n").encode())
        require(old != current, "no flag difference")
        prior = book["versions"][name]
        same([prior[k] for k in ("inputs", "module", "program", "side")],
             [files, digest(old), program(name), side], "prior identity")
        material[name] = (files, old, current)
    return material


def cmd(out, name, stage):
    args = variant(name).command(pair.translation(out, name), write=stage == "write")
    args[0] = str(ROOT / pair.BIN)
    return args


def run(history, out):
    require(not out.is_relative_to(ROOT) and not out.is_relative_to(history), "new external directory required")
    config = settings(out)
    inputs = originals(history, config)
    out.mkdir(mode=0o700)
    for sub in ("logs", "lean", "rejected", "tmp", "home"):
        (out / sub).mkdir()
    pair.write_json(out / "inputs.json", config)
    prior = os.environ.copy()
    try:
        os.environ.clear()
        os.environ.update(config["environment"])
        for name, (files, old, current) in inputs.items():
            work, dest = out / name, pair.translation(out, name)
            work.mkdir()
            for rel, contents in files["files"].items():
                (work / rel).parent.mkdir(parents=True, exist_ok=True)
                (work / rel).write_bytes(contents.encode())
            (work / "lean-toolchain").write_bytes(raw(ROOT / "lean-toolchain"))
            (work / "lakefile.toml").write_bytes(b'name = "editedInputs"\n')
            dest.write_bytes(old)
            for stage in PHASES:
                edits.run(out, name + "-" + stage, cmd(out, name, stage), work,
                          config["environment"]["LEAN_PATH"], dest, reject=stage == "stale")
                require(raw(dest) == (old if stage == "stale" else current), "unexpected output " + stage)
                if stage == "stale":
                    dest.rename(out / "rejected" / dest.name)
    finally:
        os.environ.clear()
        os.environ.update(prior)
    same(settings(out), config, "tools changed during import")
    pair.write_json(out / "flags.json", review(history, out, config))


def review(history, out, config):
    same(read(out / "inputs.json"), config, "binary or environment mismatch")
    inputs = originals(history, config)
    for folder in ("lean", "rejected"):
        inventory(out / folder, [n + ".lean" for n in CASES])
    timeline, jobs = {}, {}
    minimal = {k: config["environment"][k] for k in ("LEAN_PATH", "LEAN_NUM_THREADS")}
    for name, side in CASES.items():
        files, old, current = inputs[name]
        work, src = out / name, pair.translation(out, name)
        saved = out / "rejected" / src.name
        require(raw(saved) == old, "stale bytes changed")
        require(raw(src) == current, "unexpected change beyond flags")
        require(raw(work / "lean-toolchain") == raw(ROOT / "lean-toolchain") and
                raw(work / "lakefile.toml") == b'name = "editedInputs"\n', "private project")
        active = closure(variant(name), work)
        same(active, dict(files, roots=files["roots"][1:]), "effective source or include probe")
        require(not (work / ".lake/build").exists(), "local project shadows installed objects")
        ids = {}
        for stage in PHASES:
            stale = stage == "stale"
            label = name + "-" + stage
            success = f"Checked {files['order'][0]} as {program(name)} in {src}\n"
            error = f"Missing or stale translation {src}. Review and refresh with --write\n"
            ids[stage] = record(out, label, cmd(out, name, stage), work, minimal, timeline,
                                success="" if stale else success, error=error if stale else "",
                                dest=saved if stale else src, existing=stage != "write")
        before, after = flag_line(side)
        jobs[name] = dict(program=program(name), before=before, after=after, removed=REMOVED[side],
                          stale=digest(old), current=digest(current), order=active["order"],
                          probes=active["probes"], commands=ids)
    inventory(out / "logs", timeline)
    return dict(schema="theseus.include-flags/1", history=digest(raw(history / "history.json")),
                setup=digest(raw(out / "inputs.json")), jobs=jobs, timeline=timeline, savingsCredit=False)


def check(history, out):
    report = review(history, out, settings(out))
    same(read(out / "flags.json"), report, "changed flag record")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "check"))
    parser.add_argument("history", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    try:
        h, o = args.history.resolve(), args.out.resolve()
        if args.action == "run":
            run(h, o)
        else:
            print(json.dumps(check(h, o), indent=2, sort_keys=True))
    except (OSError, KeyError, TypeError, ValueError, IndexError) as err:
        sys.exit(f"flag evidence failed: {err}")
