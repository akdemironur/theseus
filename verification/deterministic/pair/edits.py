#!/usr/bin/env python3
"""Prepare the two fixed Phase 11 examples without changing the reference project."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import generate as pair

ROOT = pair.ROOT
TEST = Path("tests/framework/edits/Compare.lean")
PLAN = Path("verification/deterministic/matrix/plan.json")
EDITS = {
    "A": ("count.hpp", b"if (*it == key) ++hits;", b"if (*it == key) hits = hits + 1;"),
    "B": ("b/owner.hpp", b"    delete ptr;\n    ptr = replacement;",
          b"    int* retired = ptr;\n    delete retired;\n    ptr = replacement;"),
}


def copy_project(folder, inputs):
    folder.mkdir()
    for path in ["lean-toolchain", *inputs]:
        dest = folder / path
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(path, dest)
    # Only the importer's nested 'lake env lean --stdin' needs Lake here.
    # The existing dependency objects are read through LEAN_PATH.
    (folder / "lakefile.toml").write_text('name = "editedInputs"\n')


def run(out, label, argv, cwd, path, dest, reject=False):
    logs = out / "logs" / label
    logs.mkdir()
    env = {"LEAN_NUM_THREADS": "1", "LEAN_PATH": path}
    before = pair.digest(dest) if dest.exists() else None
    start = time.time_ns()
    with (logs / "stdout").open("xb") as stdout, (logs / "stderr").open("xb") as stderr:
        begin = time.monotonic_ns()
        result = subprocess.run(argv, cwd=cwd, env={**os.environ, **env}, stdin=subprocess.DEVNULL,
                                stdout=stdout, stderr=stderr)
        elapsed = time.monotonic_ns() - begin
    after = pair.digest(dest) if dest.is_file() else None
    pair.write_json(logs / "command.json", dict(argv=argv, cwd=str(cwd), environment=env,
                    start_ns=start, elapsed_ns=elapsed, exit=result.returncode, before=before,
                    after=after, stdout=pair.digest(logs / "stdout"), stderr=pair.digest(logs / "stderr")))
    print(f"{label} exit {result.returncode} {elapsed/1e9:.3f}s", flush=True)
    pair.require(result.returncode == int(reject), f"unexpected result in {logs}")
    pair.require(after and (not before or before == after), f"missing or altered {dest}")
    if reject:
        pair.require(f"Missing or stale translation {dest}." in (logs / "stderr").read_text(),
                     f"incorrect rejection in {logs}")


def functions(text):
    # Display and invalidation diagnostics. Compare.lean checks the actual imported terms.
    part = text.split(" : Theseus.Program :=\n")[1].split("\n  records :=")[0]
    return re.split(r'(?=\{ name := ")', part)[1:]


def edit(stem, ref, out, search):
    unit = pair.UNITS[stem]
    name = "Edit" + stem
    work, original = out / name, out / ("Old" + stem)
    for folder in (work, original):
        copy_project(folder, unit.sources())
    filename, old, new = EDITS[stem]
    src = work / pair.SRC / filename
    source = src.read_bytes()
    pair.require(source.count(old) == 1, f"ambiguous edit in {src}")
    src.write_bytes(source.replace(old, new))
    module = out / "lean" / (name + ".lean")
    cmd = unit.command(module)
    cmd[0] = str(ROOT / pair.BIN)
    cmd[cmd.index("--name") + 1] = "Pair.edit" + stem
    run(out, name + "-write", [*cmd, "--write"], work, search, module)
    run(out, name + "-read", cmd, work, search, module)
    # Keep name, flags, destination and include order fixed. Only source bytes change.
    run(out, name + "-false-source", cmd, original, search, module, reject=True)
    obj = out / "oleans" / (name + ".olean")
    run(out, name + "-lean", ["lake", "env", "lean", "-j1", "-R", str(module.parent),
                              "-o", str(obj), str(module)], ROOT, str(out / "oleans"), obj)
    before = pair.translation(ref, stem).read_text()
    after = module.read_text()
    for label in ("Flags", "Declarations SHA256"):
        pattern = rf"^-- {label} (.+)$"
        expected = re.findall(pattern, before, re.M)
        pair.require(len(expected) == 1 and expected == re.findall(pattern, after, re.M),
                     f"unexpected {label} change")
    closure = {path: pair.digest(work / path) for path in unit.sources()}
    files = re.findall(r"^-- (examples/\S+) SHA256 ([0-9a-f]{64})$", after, re.M)
    pair.require(files == list(closure.items()), f"unexpected {name} include order or labels")
    first, last = functions(before), functions(after)
    changed = [i for i, (a, b) in enumerate(zip(first, last, strict=True)) if a != b]
    pair.require(changed == ([9, 10, 11, 12] if stem == "A" else [4]), f"changes at {changed}")
    ids = lambda text: set(re.findall(r'\bid := "(d[0-9]+)"', text))
    pair.require(ids(before) <= ids(after), "a binder disappeared")
    added = sorted(ids(after) - ids(before))
    pair.require(added == ([] if stem == "A" else ["d5"]), f"new IDs {added}")
    return dict(inputs=closure, original=pair.digest(pair.translation(ref, stem)), module=pair.digest(module),
                olean=pair.digest(obj), changed_functions=changed, new_ids=added)


def compare(out, ref):
    obj = out / "oleans/Compare.olean"
    path = os.pathsep.join([str(out / "oleans"), str(ref / "oleans")])
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True,
                                     env={**os.environ, "LEAN_PATH": path}).strip().split(os.pathsep)
    for source, stems in ((out, ("EditA", "EditB")), (ref, ("A", "B"))):
        for stem in stems:
            name = stem + ".olean"
            found = next((Path(r) / name for r in search if (Path(r) / name).exists()), None)
            pair.require(found == source / "oleans" / name, f"wrong import for {name}")
    run(out, "Compare", ["lake", "env", "lean", "-j1", "-R", str(TEST.parent), "-o",
                         str(obj), str(TEST)], ROOT, path, obj)
    output = (out / "logs/Compare/stdout").read_text()
    names = re.findall(r"^#print axioms (\w+)$", TEST.read_text(), re.M)
    reports = re.findall(r"^'Pair\.Edits\.(\w+)' (.+)$", output, re.M)
    pair.require(names and names == [key for key, _ in reports], "incomplete comparison audit")
    for key, line in reports:
        if line != "does not depend on any axioms":
            found = re.fullmatch(r"depends on axioms: \[(.*)\]", line)
            pair.require(found and set(found[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                         f"unexpected axioms for {key}")
    return dict(comparison=pair.digest(TEST), proof=pair.digest(obj), search=search)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--inputs-only", action="store_true")
    args = parser.parse_args()
    ref, out = args.reference.resolve(), args.output.resolve()
    os.chdir(ROOT)
    os.environ["LEAN_NUM_THREADS"] = "1"
    pair.check(ref)
    pair.require(not out.is_relative_to(ROOT) and not out.is_relative_to(ref), "use a fresh external path")
    out.mkdir(mode=0o700)
    for folder in ("logs", "lean", "oleans"):
        (out / folder).mkdir()
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    selected = json.loads(PLAN.read_text())["selections"]
    summary = dict(version="theseus-fixed-edits-v1", reference=pair.digest(ref / "manifest.json"),
                   plan=pair.digest(PLAN), driver=pair.digest(__file__), edits={})
    for stem in EDITS:
        summary["edits"][stem] = dict(selection=selected["edit" + stem], **edit(stem, ref, out, search))
    if not args.inputs_only:
        summary.update(compare(out, ref))
    pair.check(ref)
    summary["commands"] = {p.parent.name: pair.digest(p) for p in sorted((out / "logs").glob("*/command.json"))}
    pair.write_json(out / "edits.json", summary)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, IndexError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(f"edit preparation failed: {exc}")
