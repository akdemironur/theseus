"""Read only the two reference translations and the five new history artifacts.

Usage: python3 -IB verification/deterministic/maintenance/history_check.py REFERENCE OUTPUT
An optional --against compares the complete result with an earlier retained report.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from history import ROOT, STEPS, closure, commands, edits, pair, program, project_files, require, versions

SLOTS = {"HistBind": [9, 10, 11, 12], "HistMove": [9, 10, 11, 12], "HistCompare": [5, 8],
         "HistLayout": [1, 2], "HistDrop": [2]}


def raw(p):
    require(p.is_file() and p.resolve() == p, f"indirect or missing file {p}")
    return p.read_bytes()


def digest(data):
    return sha256(data).hexdigest()


def read(p):
    def unique(pairs):
        require(len(dict(pairs)) == len(pairs), f"duplicate field in {p}")
        return dict(pairs)
    return json.loads(raw(p).decode(), object_pairs_hook=unique)


def same(a, b, what):
    def encode(value):
        return json.dumps(value, sort_keys=True, allow_nan=False)
    require(encode(a) == encode(b), what)


def inventory(path, names):
    require(path.is_dir() and path.resolve() == path and set(p.name for p in path.iterdir()) == set(names),
            f"inventory of {path}")


def translation(path, name, files):
    """Check the complete declaration term, labels and source digests under the printed names."""
    code = raw(path).decode()
    p = program(name)
    head, program_body = code.split(f"def {p} : Theseus.Program :=\n")
    body, decl = program_body.split(f"\ndef {p}_declarations : Theseus.Declarations {p} :=\n  ⟨")
    require(decl.endswith("⟩\n"), "declaration boundary")
    decl = decl[:-2]
    prefix, suffix = head.split("-- Declarations SHA256 ")
    same(suffix, digest(decl.encode()) + "\n" +
         "".join(f"-- {n} SHA256 {digest(data.encode())}\n" for n, data in files.items()), "native labels")
    funcs, records = body.split("\n  records :=")
    blocks = edits.functions(code)
    same(funcs, "{ funcs := [" + "".join(blocks), "function table")
    return prefix, blocks, records, decl


def compare(name, previous, actual):
    """Exact printed deltas on these fixed fixtures. Lean checks the typed judgments separately."""
    prefix, old, records, decl = previous
    slots = SLOTS[name]
    expected = old.copy()
    if name == "HistBind":
        for i in slots:
            expected[i] = old[i].replace(":22:21\"", ":22:24\"").replace(":22:23\"", ":22:26\"")
    elif name == "HistMove":
        for i in slots:
            expected[i] = re.sub(r"count\.hpp:(\d+):", lambda m: f"count.hpp:{int(m[1])+1}:", old[i])
    elif name == "HistCompare":
        for i in slots:
            require(old[i].count('"!="') == 1, "comparison operator")
            expected[i] = old[i].replace('"!="', '"=="')
    elif name == "HistLayout":
        expected[1] = old[2].replace("owner.hpp:13:", "owner.hpp:11:")
        expected[2] = old[1].replace("owner.hpp:11:", "owner.hpp:13:")
        lines = decl.split("\n")
        i, = [j for j, s in enumerate(lines) if '"~OwnerCell"' in s]
        require('"get"' in lines[i+1], "declaration order")
        lines[i], lines[i+1] = lines[i+1], lines[i]
        decl = "\n".join(lines)
    elif name == "HistDrop":
        head, rest = old[2].split("body := ")
        body, tail = rest.split(",\n              nonThrowing")
        require(body.count("Theseus.Expr.deleteObj") == 1, "missing original retirement")
        expected[2] = head + "body := Theseus.Stmt.seq [Theseus.Stmt.block []],\n              nonThrowing" + tail
    same(actual, (prefix, expected, records, decl), "unexpected translation delta " + name)
    changed = [j for j, (x, y) in enumerate(zip(old, expected, strict=True)) if x != y]
    same(changed, slots, "unoccupied function slots")
    return dict(slots=changed, declarations=digest(decl.encode()),
                functions=[re.match(r'\{ name := "([^"]+)"', x)[1] for x in actual[1]])


def record(out, label, cmd, cwd, env, timeline, *, success="", error="", dest=None, existing=False):
    folder = out / "logs" / label
    inventory(folder, ["command.json", "stdout", "stderr"])
    saved = read(folder / "command.json")
    start, elapsed = saved["start_ns"], saved["elapsed_ns"]
    require(all(type(n) is int and n > 0 for n in (start, elapsed)), "invalid time")
    if timeline:
        prev = next(reversed(timeline.values()))
        require(start >= prev["start"] + prev["elapsed"], "overlapping history commands")
    timeline[label] = dict(start=start, elapsed=elapsed, status=int(bool(error)))
    wanted = dict(argv=cmd, cwd=str(cwd), environment=env, start_ns=start, elapsed_ns=elapsed,
                  exit=int(bool(error)))
    for stream, content in [("stdout", success), ("stderr", error)]:
        data = raw(folder / stream)
        require(data == content.encode(), "diagnostic " + label)
        wanted[stream] = digest(data)
    if dest:
        value = digest(raw(dest))
        wanted.update(before=value if existing else None, after=value)
    same(saved, wanted, "command or result " + label)
    return digest(raw(folder / "command.json"))


def check(ref, out):
    ref, out = ref.resolve(), out.resolve()
    receipt = read(out / "history.json")
    inventory(out / "lean", [n + ".lean" for n in STEPS])
    inventory(out / "oleans", [n + ".olean" for n in STEPS])
    env, path = receipt["environment"], receipt["path"]
    user = {k: env[k] for k in ("HOME", "PATH", "ELAN_HOME") if k in env}
    require("PATH" in user and all(type(s) is str and s for s in user.values()), "path configuration")
    same(env, dict(**user, CLANGXX="/usr/bin/clang++-22", LEAN_NUM_THREADS="1", LC_ALL="C.UTF-8",
                   TMPDIR=str(out / "tmp")), "environment")
    expected = [ROOT / ".lake/packages" / lib / ".lake/build/lib/lean" for lib in ("Qq", "batteries", "iris/Iris")]
    roots = path.split(os.pathsep)
    same(roots[:-1], list(map(str, [*expected, ROOT / ".lake/build/lib/lean"])), "Lake support roots")
    require(Path(roots[-1]).is_absolute() and roots[-1].endswith("/lib/lean"), "toolchain support")
    timeline, versions_seen, deltas = {}, {}, {}
    lookup = record(out, "path", ["lake", "env", "printenv", "LEAN_PATH"], ROOT, env, timeline,
                    success=path + "\n")
    sources = versions()
    refs = {s: pair.translation(ref, s) for s in ("A", "B")}
    parsed = {s: translation(p, s, sources[s]) for s, p in refs.items()}
    for name, (side, previous, _) in STEPS.items():
        work, src, obj = out / name, pair.translation(out, name), out / "oleans" / (name + ".olean")
        effective = closure(pair.UNITS[side], work)
        same(effective["files"], sources[name], "source edit " + name)
        require(raw(work / "lean-toolchain") == raw(ROOT / "lean-toolchain") and
                raw(work / "lakefile.toml") == b'name = "editedInputs"\n', "private project")
        parsed[name] = translation(src, name, sources[name])
        deltas[name] = compare(name, parsed[previous], parsed[name])
        require(raw(obj).startswith(b"olean\x04\x014.37.1\0"), "object format")
        log_ids = {}
        for stage, cmd, cwd, dest in commands(out, name):
            label = name + "-" + stage
            success = error = ""
            if stage in ("write", "read"):
                success = f"Checked {effective['order'][0]} as {program(name)} in {src}\n"
            if stage == "stale":
                error = f"Missing or stale translation {dest}. Review and refresh with --write\n"
            log_ids[label] = record(out, label, cmd, cwd, dict(LEAN_NUM_THREADS="1", LEAN_PATH=path),
                                    timeline, success=success, error=error, dest=dest,
                                    existing=stage in ("read", "stale"))
        versions_seen[name] = dict(previous=previous, side=side, program=program(name), inputs=effective,
                                   module=digest(raw(src)), object=digest(raw(obj)), commands=log_ids)
    require(len({row["object"] for row in versions_seen.values()}) == len(STEPS), "duplicate object")
    inventory(out / "logs", timeline)
    same(receipt, dict(schema="theseus.history/1", pins=project_files(), environment=env, path=path, lookup=lookup,
                       reference={s: digest(raw(p)) for s, p in refs.items()}, sequence=list(STEPS),
                       versions=versions_seen), "history record")
    return dict(schema="theseus.history-review/1", history=digest(raw(out / "history.json")), commands=timeline,
                changes=deltas, stale=[key for key, row in timeline.items() if row["status"] == 1],
                scope="Source, translation and log consistency only. No proof or reuse credit.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("reference", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--against", type=Path)
    a = cli.parse_args()
    try:
        report = check(a.reference, a.output)
        if a.against:
            same(report, read(a.against.resolve()), "changed history review")
        print(json.dumps(report, indent=2, sort_keys=True))
    except (ValueError, KeyError, IndexError, AttributeError, TypeError, OSError) as e:
        sys.exit(f"history review failed: {e}")
