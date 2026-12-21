#!/usr/bin/env python3
"""One Lean server, fixed public edit pairs, observational output only."""
import argparse
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
from textwrap import dedent, indent

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "maintenance")]
from envelope import EDITS, PLANS, ROOT, closure, encode, literal, pair, require, source, text
from lsp import Server

PROOFS = {"A": "Count", "B": "Reset"}
PARENTS = {"A": "Count.Replay.exchanged", "B": "OwnerReset.Replay.exchanged"}


def once(src, old, new):
    require(src.count(old) == 1, f"missing or ambiguous replacement {old[:60]}")
    return src.replace(old, new)


def original(side, now, ref):
    """Keep the current receipt wrapper. Substitute the actual original local sibling."""
    if side == "A":
        src = now.replace("Pair.editA", "Pair.a")
        src = once(src, "Iteration a Pair.a edited", "Iteration a Pair.a body")
        old = next(s.strip() for s in ref.splitlines() if "exact scopeOne (ready.count" in s)
        start = src.index("    let c := ready.count")
        end = src.index("  · simp only [Iteration,eq,↓reduceIte,false_and", start)
        src = src[:start] + "    " + old + "\n" + src[end:]
        src = once(src, "after.branch eq _ replacement", "after.branch eq _ hit")
        src = src.replace("Pair.Edits.getA", "Accumulator.getDef")
        src = src.replace("editedFieldA", "Accumulator.valueDef")
        src = once(src, "atReturn Pair.Edits.retained.2.1 _", "atReturn rfl _")
    else:
        src = now.replace("Pair.editB", "Pair.b")
        src = once(src, "Parent a Pair.b 3", "Parent a Pair.b 2")
        src = once(src, "after.apply edited rfl rfl (destructor current)",
                   "after.apply Source.selected rfl rfl validB.binding")
        start = ref.index("    refine (Replace.enter Source.selected")
        end = ref.index("  · intro j n target", start)
        sibling = indent(dedent(ref[start:end]), "  ")
        start = src.index("  refine (Replace.enter edited")
        src = src[:start] + sibling + src[src.index("\n#print axioms exchanged", start):]
        src = src.replace("Pair.Edits.getB", "oldB").replace("editedFieldB", "OwnerDestroy.ptrB")
        src = once(src, "atReturn Pair.Edits.retained.2.2.2.1 _", "atReturn rfl _")
    decls = r"^(?:theorem|def) (\w+)"
    names = ["external", "accepted", "exchanged", "site" + side, "retained" + side]
    for v in (src, now):
        require(re.findall(decls, v, re.M) == names, "parent boundaries changed")
    return src


def stage(fresh, reuse, proofs, edits, out):
    """Use trusted local prerequisites only. Compare the envelope as data."""
    work, deps = out / "work", out / "deps"
    out.mkdir()
    for folder in (work, deps, out / "versions", out / "tmp"):
        folder.mkdir()
    require(not any((d / fn).exists() for d in work.parents
                    for fn in ("lakefile.lean", "lakefile.toml")), "use an external workspace")
    book = literal(fresh / "envelope.json")
    require(book["version"] == "theseus-edits-1", "unrecognized prerequisite")
    proof = book["proof"]
    cfg = book["environment"]
    pinned = text(ROOT / "lean-toolchain")
    require(pinned == proof["sources"]["lean-toolchain"] and
            pinned.strip() == "leanprover/lean4:v4.37.1", "unexpected toolchain")
    (work / "lean-toolchain").write_text(pinned)

    env = dict(HOME=os.environ["HOME"], PATH=os.environ["PATH"], LC_ALL="C.UTF-8",
               LEAN_NUM_THREADS="1", TMPDIR=str(out / "tmp"))
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True,
                                          cwd=ROOT, timeout=10, env=env).strip())
    lib = ROOT / ".lake"
    paths = [lib / "packages" / package / ".lake/build/lib/lean"
             for package in ("Qq", "batteries", "iris/Iris")]
    paths += [lib / "build/lib/lean", prefix / "lib/lean"]
    require([str(p) for p in paths] == cfg["search"][1:6], "different project path")
    env.update(LEAN_PATH=os.pathsep.join(map(str, [deps, *paths])),
               PATH=f"{prefix}/bin:" + env["PATH"])
    lean = str(prefix / "bin/lean")
    for obj in (lean, str(prefix / "bin/lake"), str(prefix / "lib/lean/libleanshared.so")):
        require(pair.digest(obj) == cfg["ids"][obj], "different Lean installation")
    lean_version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True,
                                           env=env, timeout=10)
    require(lean_version == cfg["versions"]["lean"], "different Lean version")

    def checked(mod):
        path = source(mod)
        data = text(path)
        require(data == proof["sources"][str(path.relative_to(ROOT))], f"different {mod}")
        return data

    objects = {}
    for release, modules in (
        (fresh, "A B AB BA EditA EditB Compare ReceiptProfiles"),
        (reuse, "Count Reset Replace ReuseCount ReuseReset Observers"),
        (proofs, "Accumulator AccumulatorPublic OwnerDestroy Shift"),
    ):
        for mod in modules.split():
            src = release / "objects" / (mod + ".olean")
            rec = proof["modules"][mod]
            digest = pair.digest(src)
            if release == fresh:
                require(rec["fresh"], "expected a fresh prerequisite")
                if mod in ("Compare", "ReceiptProfiles"):
                    require(checked(mod) == text(fresh / "src" / (mod + ".lean")), mod)
            else:
                checked(mod)
                require(digest == rec["objectId"], f"changed object {mod}")
            dst = deps / src.name
            shutil.copyfile(src, dst)
            require(pair.digest(dst) == digest, f"unstable object {mod}")
            objects[mod] = digest

    docs = {}
    for side, suffix in PROOFS.items():
        expected = closure(pair.UNITS[side], ROOT)
        edited = closure(pair.UNITS[side], edits / ("Edit" + side))
        file, old, new = EDITS[side]
        key = str(pair.SRC / file)
        files = dict(expected["files"])
        files[key] = once(files[key], old.decode(), new.decode())
        require(edited["files"] == files, "wrong source edit")
        versions = []
        for name, tree in ((side, expected), ("Edit" + side, edited)):
            data = text(fresh / "src" / (name + ".lean"))
            record = book["native"][name]
            require(data == record["code"] and all(record[k] == v for k, v in tree.items()),
                    f"stale translation {name}")
            versions.append(data)
        docs["Generated" + side] = versions
        receipt = PLANS[side]
        raw = text(fresh / "src" / receipt)
        require(raw == book["plans"][side], "receipt drift")
        (work / receipt).write_text(raw)
        name = "Receipt" + suffix
        now = checked(name)
        require(now == text(fresh / "src" / (name + ".lean")), name)
        docs[name] = [original(side, now, checked("Reuse" + suffix)), now]
        target, axioms = proof["targets"][PARENTS[side]]
        require("Pair.edit" + side in target and
                axioms == ["Classical.choice", "Quot.sound", "propext"], "unexpected target")
    for name, versions in docs.items():
        for number, data in enumerate(versions, 1):
            (out / "versions" / f"{name}-{number}.lean").write_text(data)
        (work / (name + ".lean")).write_text(versions[0])
    meta = dict(envelope=pair.digest(fresh / "envelope.json"), objects=objects,
                command=[lean, "--server", "-j1"], lean=lean_version, path=env["LEAN_PATH"],
                scripts={f.name: pair.digest(f) for f in HERE.glob("*.py")},
                inputs=[str(p) for p in (fresh, reuse, proofs, edits)])
    return docs, meta, env


def position(src, needle, offset=1):
    require(src.count(needle) == 1, f"not a single reference to {needle}")
    before = src[:src.index(needle) + offset]
    return dict(line=before.count("\n"), character=len(before.split("\n")[-1].encode("utf-16-le")) // 2)


def changes(old, new):
    """Disjoint line edits in reverse order, preserving the coordinates in the old buffer."""
    a, b = old.splitlines(True), new.splitlines(True)
    require(max(len(a), len(b)) <= 4096 and old.endswith("\n") and new.endswith("\n"),
            "unexpected line format")
    edits = []
    for tag, i, j, k, l in reversed(difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes()):
        if tag != "equal":
            edits.append(dict(range=dict(start=dict(line=i, character=0),
                                         end=dict(line=j, character=0)), text="".join(b[k:l])))
            a[i:j] = b[k:l]
    require(edits and "".join(a) == new, "invalid edit script")
    return edits


def probe(name, version, data):
    if name.startswith("Generated"):
        header = name[-1].lower() if version == 1 else "edit" + name[-1]
        loc = position(data, f"def Pair.{header} : Theseus.Program", 9)
        return loc, loc
    sibling = {"ReceiptCount": ["exact scopeOne (ready.count", "exact scopeOne (c.assign"],
               "ReceiptReset": ["refine (Replace.dropOld", "refine (Replace.capture"]}
    return position(data, "theorem exchanged", 9), position(data, sibling[name][version-1])


def collect(out, docs, meta, env):
    work = out / "work"
    with (out / "server.stderr").open("xb") as log:
        started = time.monotonic_ns()
        server = Server(meta["command"], work, env, log)
        try:
            meta.update(server=server.start(work), startNs=time.monotonic_ns()-started)
            for name, versions in docs.items():
                uri = (work / (name + ".lean")).as_uri()
                session = None
                for number, data in enumerate(versions, 1):
                    payload = data if number == 1 else changes(*versions)
                    hover, goal = probe(name, number, data)
                    session, snap = server.observe(uri, number, payload, hover, goal, session)
                    snap.update(textHash=hashlib.sha256(data.encode()).hexdigest(),
                                changes=payload if number == 2 else [])
                    (out / f"{name}-{number}.json").write_bytes(encode(snap))
                    print(f"{name} v{number} synchronized", flush=True)
                server.send(method="textDocument/didClose", params={"textDocument": {"uri": uri}})
            server.close()
        finally:
            server.abort()
    meta.update(liveNs=time.monotonic_ns()-started, freshAcceptance=False, savings=None)
    (out / "session.json").write_bytes(encode(meta))


def deadline(*_):
    raise TimeoutError("editor session limit exceeded")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ("fresh", "reuse", "proofs", "edits", "out"):
        ap.add_argument(key, type=lambda p: Path(p).resolve())
    args = ap.parse_args()
    signal.signal(signal.SIGALRM, deadline)
    signal.alarm(240)
    started = time.monotonic_ns()
    docs, meta, env = stage(**vars(args))
    meta.update(preparationNs=time.monotonic_ns()-started)
    collect(args.out, docs, meta, env)


if __name__ == "__main__":
    main()
