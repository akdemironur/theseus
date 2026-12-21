#!/usr/bin/env python3
"""Build or check the public pair's declaration-bearing native imports."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from dataclasses import dataclass

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent.relative_to(ROOT)
SRC = Path("examples/deterministic")
BIN = Path(".lake/build/bin/theseus")
VERSION = "theseus-pair-v1"
CHECK = HERE / "PairBindings.lean"
A = ("accumulation.hpp", "a/accumulator.hpp", "count.hpp")
B = ("b/owner.hpp",)


@dataclass(frozen=True)
class Unit:
    stem: str
    name: str
    roots: tuple
    headers: tuple
    client: str = ""

    def sources(self):
        paths = ((self.client,) if self.client else ()) + self.headers
        return [str(SRC / path) for path in paths]

    def command(self, dest, write=False):
        mode = ["--link", str(SRC / self.headers[0])] if self.client else ["--library"]
        includes = [arg for root in self.roots for arg in ("--include", str(SRC / root))]
        return [str(BIN), "import", self.sources()[0], str(dest), "--name", self.name,
                *mode, "--declarations", *includes, *(["--write"] if write else [])]


def units():
    for stem, roots, headers, clients in (
        ("A", ("", "a"), A, ("step", "refuse")),
        ("B", ("b",), B, ("transfer", "recover")),
        ("AB", ("ab", "", "a", "b"), ("ab/both.hpp", *A, *B), ("combined",)),
        ("BA", ("ba", "", "a", "b"), ("ba/both.hpp", *B, *A), ("combined",)),
        ("Alternative", ("", "alternative"),
         (A[0], "alternative/accumulator.hpp", A[2]), ("step", "refuse")),
    ):
        yield Unit(stem, "Pair." + stem.lower(), roots, headers)
        for client in clients:
            suffix = ("" if client == "combined" else client.capitalize()) + stem
            yield Unit("Client" + suffix, "Pair.client" + suffix, roots, headers, client + ".cpp")


UNITS = {unit.stem: unit for unit in units()}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_json(path, record):
    with path.open("x") as stream:
        json.dump(record, stream, indent=2, sort_keys=True)
        stream.write("\n")


def inputs():
    paths = {str(BIN), str(HERE / "generate.py"), str(CHECK), "lean-toolchain",
             "lake-manifest.json"}
    for module in ("Declarations", "Header", "Framework/Select", "Framework/Occurrence"):
        paths.add(f"Theseus/{module}.lean")
        paths.add(f".lake/build/lib/lean/Theseus/{module}.olean")
    for unit in UNITS.values():
        paths.update(unit.sources())
    return {path: digest(path) for path in sorted(paths)}


def translation(out, stem):
    return out / "lean" / f"{stem}.lean"


def control(out, case):
    if case == "stale":
        # Change a real binder, leaving its uses and provenance untouched.
        original = translation(out, "A").read_bytes()
        changed = original.replace(b'id := "d1"', b'id := "d999"', 1)
    else:
        # Keep the expected AB metadata and names. Substitute only BA's program.
        original = translation(out, "AB").read_bytes()
        ba = translation(out, "BA").read_bytes()
        body = ba.split(b" : Theseus.Program :=\n", 1)[1].split(b"\ndef Pair.ba_declarations", 1)[0]
        head, tail = original.split(b" : Theseus.Program :=\n", 1)
        labels = tail.split(b"\ndef Pair.ab_declarations", 1)[1]
        changed = head + b" : Theseus.Program :=\n" + body + b"\ndef Pair.ab_declarations" + labels
    require(changed != original, f"{case} control did not change the copied program")
    return changed


def commands(out):
    for unit in UNITS.values():
        dest = translation(out, unit.stem)
        yield "write", unit.stem, unit.command(dest, True), dest
        yield "read", unit.stem, unit.command(dest), dest
    for case, stem in (("stale", "A"), ("wrong-order", "AB")):
        dest = out / "controls" / f"{case}.lean"
        yield case, stem, UNITS[stem].command(dest), dest
    for stem in [*UNITS, "PairBindings"]:
        src = CHECK if stem == "PairBindings" else translation(out, stem)
        dest = out / "oleans" / f"{stem}.olean"
        yield "lean", stem, ["lake", "env", "lean", "-j1", "-R", str(src.parent),
                             "-o", str(dest), str(src)], dest


def inventory(out):
    result = {}
    for stem, unit in UNITS.items():
        path = translation(out, stem)
        text = path.read_text()
        files = re.findall(r"^-- (examples/\S+) SHA256 ([0-9a-f]{64})$", text, re.M)
        expected = [(src, digest(src)) for src in unit.sources()]
        require(files == expected, f"{stem} has different native inputs or include order")
        tag = f"def {unit.name} : Theseus.Program :=\n"
        require(text.count(tag) == 1 and f"def {unit.name}_declarations :" in text,
                f"wrong module identity for {stem}")
        funcs, records = text.split(tag)[1].split("\n  records :=", 1)
        names = r'\{ name := "([^"]+)"'
        result[stem] = dict(program=unit.name, sha256=digest(path), inputs=unit.sources(),
                            functions=re.findall(names, funcs), records=re.findall(names, records))
    return result


def environment(out):
    return {"LEAN_NUM_THREADS": "1", "LEAN_PATH": str(out / "oleans")}


def execute(out, index, mode, stem, argv, dest, pins):
    directory = out / "logs" / f"{index:02d}-{mode}-{stem}"
    directory.mkdir()
    if mode in ("stale", "wrong-order"):
        with dest.open("xb") as stream:
            stream.write(control(out, mode))
    before = digest(dest) if dest.exists() else None
    start = time.time_ns()
    with (directory / "stdout").open("xb") as stdout, (directory / "stderr").open("xb") as stderr:
        begin = time.monotonic_ns()
        proc = subprocess.run(argv, env={**os.environ, **environment(out)},
                              stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr)
        elapsed = time.monotonic_ns() - begin
    row = dict(mode=mode, module=stem, argv=argv, start_ns=start, elapsed_ns=elapsed,
               exit=proc.returncode, before=before, after=digest(dest) if dest.is_file() else None,
               stdout=digest(directory / "stdout"), stderr=digest(directory / "stderr"))
    write_json(directory / "command.json", row)
    print(f"{index:02d} {mode} {stem} exit {proc.returncode} {elapsed/1e9:.3f}s", flush=True)
    if mode == "read":
        for name in UNITS[stem].sources():
            require(digest(name) == pins[name], f"source changed during native checks: {name}")


def verify_row(out, index, mode, stem, argv, dest):
    folder = out / "logs" / f"{index:02d}-{mode}-{stem}"
    row = json.loads((folder / "command.json").read_text())
    require((row["mode"], row["module"], row["argv"]) == (mode, stem, argv),
            f"wrong command in {folder}")
    for stream in ("stdout", "stderr"):
        require(row[stream] == digest(folder / stream), f"changed {folder / stream}")
    negative = mode in ("stale", "wrong-order")
    require(row["exit"] == (1 if negative else 0), f"unexpected exit in {folder}")
    require(row["elapsed_ns"] > 0 and row["start_ns"] > 0, f"missing time in {folder}")
    require(dest.is_file() and not dest.is_symlink() and digest(dest) == row["after"],
            f"changed output {dest}")
    expected_before = None if mode in ("write", "lean") else row["after"]
    require(row["before"] == expected_before, f"invalid before/after digest for {dest}")
    if negative:
        require(dest.read_bytes() == control(out, mode), f"changed {mode} control")
        require(f"Missing or stale translation {dest}." in (folder / "stderr").read_text(),
                f"unexpected rejection in {folder}")
    if stem == "PairBindings":
        output = (folder / "stdout").read_text()
        names = re.findall(r"^#print axioms (\w+)$", CHECK.read_text(), re.M)
        reports = re.findall(r"^'Pair.Bindings\.(\w+)' (.+)$", output, re.M)
        require(names and names == [key for key, _ in reports], "incomplete binding audit")
        for key, line in reports:
            if line == "does not depend on any axioms":
                continue
            found = re.fullmatch(r"depends on axioms: \[(.*)\]", line)
            require(found and set(found[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                    f"unexpected axioms for {key}: {line}")
    return digest(folder / "command.json")


def check(out):
    manifest = json.loads((out / "manifest.json").read_text())
    require(manifest["version"] == VERSION and manifest["cwd"] == str(ROOT) and
            manifest["environment"] == environment(out), "wrong pair version, worktree or output")
    require(inputs() == manifest["inputs"] == json.loads((out / "inputs.json").read_text()),
            "changed driver, native importer or project inputs")
    expected = {
        "lean": {stem + ".lean" for stem in UNITS},
        "oleans": {stem + ".olean" for stem in [*UNITS, "PairBindings"]},
        "controls": {"stale.lean", "wrong-order.lean"},
    }
    for folder, names in expected.items():
        path = out / folder
        require(not path.is_symlink() and {item.name for item in path.iterdir()} == names,
                f"inconsistent file inventory in {path}")
    require(manifest["search"] == json.loads((out / "lean-path.json").read_text()),
            "changed Lean search path record")
    rows = [verify_row(out, index, *args) for index, args in enumerate(commands(out), 1)]
    require(rows == manifest["commands"], "changed command evidence")
    require(len(list((out / "logs").iterdir())) == len(rows), "unexpected log directories")
    require(json.loads((out / "bindings.json").read_text()) == inventory(out), "changed inventory")
    print(f"Checked {len(UNITS)} native modules, {len(rows)} commands, 8 links and 2 controls")


def run(out):
    require(not out.is_relative_to(ROOT), "choose a fresh directory outside the worktree")
    pins = inputs()
    out.mkdir(mode=0o700)
    for folder in ("lean", "oleans", "logs", "controls"):
        (out / folder).mkdir()
    write_json(out / "inputs.json", pins)
    # Lake puts its own search roots before inherited LEAN_PATH. Reject shadowing
    # in the project instead of accidentally checking unrelated objects.
    roots = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                    env={**os.environ, **environment(out)}, text=True)
    search = roots.strip().split(os.pathsep)
    require(str(out / "oleans") in search, "Lake dropped the generated module path")
    for root in search[:search.index(str(out / "oleans"))]:
        for stem in UNITS:
            candidate = Path(root) / (stem + ".olean")
            require(not candidate.exists(), f"generated import shadowed by {candidate}")
    write_json(out / "lean-path.json", search)
    rows = []
    for index, args in enumerate(commands(out), 1):
        execute(out, index, *args, pins)
        rows.append(verify_row(out, index, *args))
    require(inputs() == pins, "project inputs changed during generation")
    write_json(out / "bindings.json", inventory(out))
    write_json(out / "manifest.json", dict(version=VERSION, cwd=str(ROOT), inputs=pins,
                                          environment=environment(out), search=search, commands=rows))
    check(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("run", "check"))
    parser.add_argument("directory", type=Path)
    opts = parser.parse_args()
    out = opts.directory.resolve()
    os.chdir(ROOT)
    (run if opts.command == "run" else check)(out)


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError, IndexError, TypeError) as error:
        sys.exit(f"pair check failed: {error}")
