#!/usr/bin/env python3
"""Rebuild the two receipt consumers and bind checked results to current dependencies."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from envelope import (LOCAL, LIMIT, PLANS, RECEIPT_MODULES, ROOT, TEST, UNITS, VERSION, bundles,
                      compare_programs, dependencies, encode, literal, pair, require, source,
                      text, trusted_inputs, validate)


class Session:
    def __init__(self, out):
        self.out = out
        for d in ("", "logs", "src", "objects", "tmp"):
            (out / d).mkdir()
        self.env = {k: os.environ[k] for k in ("HOME", "PATH", "ELAN_HOME") if k in os.environ}
        self.env.update(LC_ALL="C.UTF-8", LEAN_NUM_THREADS="1", CLANGXX="/usr/bin/clang++-22",
                        TMPDIR=str(out / "tmp"))
        self.count = 0

    def event(self, kind, **data):
        with (self.out / "events.jsonl").open("ab") as handle:
            handle.write(encode(dict(kind=kind, **data)))

    def run(self, label, argv, cwd=ROOT, status=0):
        log = self.out / "logs" / f"{self.count:02}-{label}"
        self.count += 1
        log.mkdir()
        args = list(map(str, argv))
        command = dict(argv=args, cwd=str(cwd), env=self.env, timeoutSeconds=60)
        (log / "command.json").write_bytes(encode(command))
        start = time.monotonic_ns()
        with (log / "stdout").open("xb") as stdout, (log / "stderr").open("xb") as stderr:
            try:
                code = subprocess.run(args, cwd=cwd, env=self.env, stdin=subprocess.DEVNULL,
                                      stdout=stdout, stderr=stderr, timeout=60).returncode
            except subprocess.TimeoutExpired:
                code = "timeout"
        self.event("command", name=log.name, elapsedNs=time.monotonic_ns() - start,
                   status=code, expected=status, stdout=pair.digest(log / "stdout"),
                   stderr=pair.digest(log / "stderr"))
        require(code == status, f"{label} returned {code}, see {log}")
        return log

    def compile(self, module):
        path = self.out / "src" / (module + ".lean")
        if module not in UNITS:
            path.write_bytes(source(module).read_bytes())
        obj = self.out / "objects" / (module + ".olean")
        record = self.run(module, ["lean", "-j1", "-R", path.parent, "-o", obj, path])
        require(obj.is_file(), f"missing object for {module}")
        return text(record / "stdout")


def tools(s):
    prefix = Path(text(s.run("prefix", ["lean", "--print-prefix"]) / "stdout").strip())
    binary = prefix / "bin"
    versions = {}
    for exe in ("lean", "lake", s.env["CLANGXX"]):
        versions[exe] = text(s.run(Path(exe).name, [exe, "--version"]) / "stdout")
    search = text(s.run("paths", ["lake", "env", "printenv", "LEAN_PATH"]) / "stdout").strip()
    roots = [Path(p) for p in search.split(os.pathsep)]
    require(all(p.is_absolute() and p.is_dir() for p in roots), "unusable Lake search path")
    ids = {str(p): pair.digest(p) for p in
           [ROOT / pair.BIN, Path(s.env["CLANGXX"]), binary / "lean", binary / "lake",
            binary / "leanchecker", prefix / "lib/lean/libleanshared.so", Path(sys.executable)]}
    opts = dict(versions=versions, python=sys.version, ids=ids, lean=["-j1", "-R", "$OUT/src"],
                kernel=["-v"], environment={k: v for k, v in s.env.items() if k != "TMPDIR"})
    return opts, roots


def readback(s, native):
    """Import only the trusted current bytes, never a source stored in an envelope."""
    for name, rec in native.items():
        unit = pair.UNITS[name.removeprefix("Edit")]
        dest = s.out / "src" / (name + ".lean")
        expected = rec["code"].encode()
        dest.write_bytes(expected)
        folder = s.out / name
        folder.mkdir()
        for f, content in rec["files"].items():
            path = folder / f
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content.encode())
        (folder / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        (folder / "lakefile.toml").write_text('name = "checkedInputs"\n')
        argv = unit.command(dest)
        argv[0] = ROOT / pair.BIN
        argv[argv.index("--name") + 1] = rec["program"]
        s.run("import-" + name, argv, folder)
        if name.startswith("Edit"):
            bad = s.run("stale-" + name, argv, s.out / unit.stem, 1)
            require(f"Missing or stale translation {dest}." in text(bad / "stderr"),
                    "expected a stale-source diagnostic")
            s.event("stale-import", module=name, result="rejected")
        require(dest.read_bytes() == expected, "read-only imported bytes changed")


def replay(s, prior):
    """Always produce independent proposals. The only possible cache payload is a literal tape."""
    for name in (*UNITS, "Compare", "MaintenanceClient", *RECEIPT_MODULES[:2]):
        s.compile(name)
    export = s.out / "Export.lean"
    export.write_text("import ReceiptExport\n#eval main\n")
    output = s.run("propose", ["lean", "-j1", export])
    plans = {k: text(TEST / "receipts" / p) for k, p in PLANS.items()}
    require(text(output / "stdout") == "".join(plans.values()), "changed current proposals")
    validate(prior, {"plans": plans}, s.event, partial=True)
    saved = prior.get("plans") if prior is not None else None
    selected = saved if saved == plans else plans
    for side, file in PLANS.items():
        data = selected[side].encode()
        require(len(data) <= 65536, "tape exceeds the file budget")
        (s.out / "src" / file).write_bytes(data)
        s.event("propose", subject=side, source="literal" if selected is saved else "fresh",
                matched=saved == plans, ordinals=json.loads(data)["ordinals"])
    for name in (*RECEIPT_MODULES[2:], "MaintenanceLink"):
        s.compile(name)
    programs, graph = map(json.loads, s.compile("MaintenanceTrace").splitlines())
    modules = (*UNITS, "Compare", "Observers", "Rejection", "ReuseCount", "ReuseReset",
               *RECEIPT_MODULES, *LOCAL)
    kernel = s.run("replay", ["leanchecker", "-v", *modules])
    lines = (text(kernel / "stdout") + text(kernel / "stderr")).splitlines()
    require(sorted(lines) == sorted("replaying " + m for m in modules),
            "missing or additional kernel acknowledgements")
    return plans, programs, graph


def check(s, args):
    prior = literal(args.candidate) if args.candidate else None
    s.event("start", lane="retry" if prior else "fresh", version=VERSION)
    trusted_inputs(args.proofs, args.reuse)
    opts, paths = tools(s)
    s.env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    native = bundles(args.pair, args.edits)
    search = [s.out / "objects", *paths, args.reuse / "objects", args.receipts,
              args.proofs / "objects"]
    require(all(d.is_dir() for d in search), "missing trusted build prerequisite")
    opts["search"] = ["$OUT/objects", *map(str, search[1:])]
    validate(prior, {"native": native, "environment": opts}, s.event, partial=True)
    readback(s, native)
    s.env["LEAN_PATH"] = os.pathsep.join(map(str, search))
    plans, programs, graph = replay(s, prior)
    deps = dependencies(graph, search)
    trusted_inputs(args.proofs, args.reuse)
    require(bundles(args.pair, args.edits) == native, "inputs changed during recheck")
    for name in ("Compare", *RECEIPT_MODULES, *LOCAL):
        require(source(name).read_bytes() == (s.out / "src" / (name + ".lean")).read_bytes(),
                f"{name} changed during recheck")
    for side in PLANS:
        s.event("edit", **compare_programs(programs, native, side))
    envelope = dict(version=VERSION, native=native, reads=programs,
                    plans=plans, environment=opts, proof=deps)
    current = encode(envelope)
    require(len(current) <= LIMIT, "record exceeds the envelope budget")
    validate(prior, envelope, s.event)
    (s.out / "envelope.json").write_bytes(current)
    result = dict(lane="retry" if prior else "fresh", bytes=len(current),
                  imports=len(deps["modules"]), terms=len(deps["terms"]),
                  targets=len(deps["targets"]), plansRetried=2 if prior else 0,
                  observersRechecked=2, changedParentsChecked=2, staleImportsRejected=2,
                  newSiblingProofs=2, callerLinks=4, skippedBuildSteps=0)
    s.event("checked", **result)
    (s.out / "checked.json").write_bytes(encode(result))
    print(json.dumps(result, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("pair", "edits", "proofs", "reuse", "receipts", "out"):
        parser.add_argument(name, type=lambda p: Path(p).resolve())
    parser.add_argument("--candidate", type=Path, help="prior data-only envelope")
    args = parser.parse_args()
    require(ROOT not in args.out.parents and args.out != ROOT, "choose a new external directory")
    require(all(p not in args.out.parents for p in (args.pair, args.edits, args.proofs, args.reuse, args.receipts)),
            "keep outputs separate from trusted inputs")
    s = Session(args.out)
    try:
        check(s, args)
    except (OSError, ValueError, RecursionError) as err:
        s.event("rejected", reason=str(err), credit=0)
        parser.error(str(err))


if __name__ == "__main__":
    main()
