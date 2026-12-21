"""Reconcile one warm Lake build with its two measured proof commands.

For the pinned Lake format only. Lake's trace fingerprints are metadata.
The caller independently validates the entire inventory, exact sources,
sidecars, producer, installed proof dependencies and named replay.
"""
from hashlib import sha256
from pathlib import Path
import re

import metrics

# Use the same strict JSON, file and equality checks as the command reader.
_read, _text, _digest, _same, _require = (metrics._READER[k] for k in
    ("read", "text", "digest", "same", "require"))
LIB = Path(".lake/build/lib/lean")
IR = Path(".lake/build/ir")
TOOL = "leanprover/lean4:v4.37.1"
VERSION = "Lean 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36"
NIL = "00000000000006bb"
NAMES = {"MeasuredCount": "2b3dadbd29e0afb1", "MeasuredReset": "860f813c5b449d73",
         "EditInputs": "527f3bca2230da09"}


def _job(root, logs, mod):
    base = logs / mod
    cmd = _read(base.with_suffix(".cmd"))
    status = _read(base.with_suffix(".status"))
    env = cmd["env"]
    home = Path(env["HOME"])
    _require(home.is_absolute() and ".." not in home.parts and
             all(Path(p).is_absolute() for p in env["PATH"].split(":")),
             "build environment paths")
    _same(_text(root / "lean-toolchain"), TOOL + "\n", "wrong toolchain")
    _same(cmd, dict(cwd=str(root), args=["lake", "-v", "build", "+" + mod + ":olean"],
                    timeout=240, env=dict(HOME=str(home), PATH=env["PATH"], LC_ALL="C.UTF-8",
                                          ELAN_TOOLCHAIN=TOOL, LEAN_NUM_THREADS="1")), "Lake invocation")
    stdout = _text(base.with_suffix(".stdout"))
    _require(not _text(base.with_suffix(".stderr")), "unexpected stderr")
    elapsed = status["elapsedNs"]
    _require(type(elapsed) is int and elapsed > 0, "job elapsed")
    _same(status, dict(cmd, code=0, elapsedNs=elapsed, stderr=sha256(b"").hexdigest(),
                       stdout=sha256(stdout.encode()).hexdigest()), "Lake status")
    return stdout, home / ".elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"


def _fingerprint(value):
    _require(isinstance(value, str) and re.fullmatch("[0-9a-f]{16}", value), "Lake fingerprint")
    return value


def _trace(root, mod, lean, before, after):
    reused = mod == "EditInputs"

    def artifact(rel):
        old, new = before[str(rel)], after[str(rel)]
        _require(re.fullmatch("[0-9a-f]{64}", old) and _digest(root / rel) == new, "artifact " + str(rel))
        if reused or rel.suffix in {".lean", ".olean", ".trace"}:
            _require((old == new) == reused, "unexpected reuse " + str(rel))
        return root / rel

    source = _text(artifact(Path(mod + ".lean")))
    trace = _read(artifact(LIB / (mod + ".trace")))
    setup = _read(artifact(IR / (mod + ".setup.json")))
    imports = {} if reused else {"EditInputs": [[str(root / LIB / "EditInputs.olean")]]}
    _same(setup, dict(plugins=[], dynlibs=[], options={}, package="theseusEdit", name=mod,
                      isModule=False, importArts=imports), "setup " + mod)

    # Lake echoes the original command of a replayed job. Only read artifacts
    # from this arm's copy, never follow a pathname supplied by the trace.
    inputs = trace["inputs"]
    cwd = Path(inputs[3][0]).parent if reused else root
    _require(cwd.is_absolute() and ".." not in cwd.parts and (not reused or cwd.name == "original"),
             "trace directory")
    deps = NIL
    if not reused:
        _, [_, [_, imported]] = inputs[0]
        deps = [["EditInputs transitive imports (legacy)", NIL],
                ["EditInputs:importAllArts", _fingerprint(imported[1][1])]]
    libraries = ["import dynlibs", "package external libraries", "module dynlibs", "module plugins"]
    _same(inputs, [
        ["deps", [[f"theseusEdit/{mod}:extraDep", "3bbcb9642bf89ff6"], ["imports", deps]]],
        ["libs", [[name, NIL] for name in libraries]],
        [VERSION, "485c9e081f019b16"], [str(cwd / (mod + ".lean")), _fingerprint(inputs[3][1])],
        ["options", NIL], ["isModule: false", "feefd2a0d3a1847e"],
        ["Module.name: " + mod, NAMES[mod]], ["Package.id?: (some theseusEdit)", "3bc5cc3a8ba9b3f9"],
        ["Module.leanArgs: #[-j1, -DElab.async=false]", "51a3ec7fa20ddf4f"]], "inputs " + mod)

    def output(folder, suffix):
        artifact(folder / (mod + suffix))
        return _fingerprint(_text(artifact(folder / (mod + suffix + ".hash")))) + suffix

    outputs = dict(m=False, o=[output(LIB, ".olean")], i=output(LIB, ".ilean"), c=output(IR, ".c"))
    _require(not re.search(r"\s", str(cwd) + str(lean)), "ambiguous command path")
    lib, ir = cwd / LIB, cwd / IR
    command = (f".> LEAN_PATH={lib} {lean} -j1 -DElab.async=false {cwd}/{mod}.lean "
               f"-o {lib}/{mod}.olean -i {lib}/{mod}.ilean -c {ir}/{mod}.c "
               f"--setup {ir}/{mod}.setup.json --json")
    messages = [dict(level="trace", message=command)]
    if not reused:
        messages.extend(dict(level="info", message=m["message"]) for m in trace["log"][1:])
    _same(trace, dict(schemaVersion="2025-09-10", synthetic=False, log=messages, outputs=outputs,
                      inputs=inputs, depHash=_fingerprint(trace["depHash"])), "trace " + mod)
    return source, ["trace: " + command] + ["info: " + m["message"] for m in messages[1:]]


def _positions(source, case, arm):
    lines = source.splitlines()
    getter = "retained" + ("A" if case == "Count" else "B")
    for needle in (["resolve_file%"] if arm == "direct" else []) + [
            "cost_theorem exchanged ", "#print axioms exchanged",
            "cost_theorem " + getter + " ", "#print axioms " + getter]:
        hits = [(n, s.index(needle)) for n, s in enumerate(lines, 1) if needle in s]
        _require(len(hits) == 1, "missing or ambiguous location " + needle)
        yield hits[0]


def read(root, logs, case, arm):
    """Return exactly the metrics reader's report after validating the job."""
    _require(case in ("Count", "Reset") and arm in ("direct", "subproof"), "unknown selection")
    root, logs = root.absolute(), logs.absolute()
    _require(root.name == arm, "arm directory")
    mod = "Measured" + case
    try:
        stdout, lean = _job(root, logs, mod)
        before, after = (_read(logs / name) for name in ("before.json", "after.json"))
        _, replay = _trace(root, "EditInputs", lean, before, after)
        source, own = _trace(root, mod, lean, before, after)
        rows = stdout.split("\n")
        _require(re.fullmatch(rf"ℹ \[6/6\] Built {mod} \([0-9]+(?:ms|(?:\.[0-9])?s)\)", rows[7]),
                 "missing own Built job")
        _same(rows, ["✔ [0/6] Ran job computation", "✔ [1/6] Ran theseusEdit:extraDep",
                     f"✔ [2/6] Ran theseusEdit/{mod}:extraDep", "✔ [3/6] Ran theseusEdit/EditInputs:extraDep",
                     "ℹ [4/6] Replayed EditInputs", *replay, "✔ [5/6] Ran EditInputs:irArts", rows[7],
                     *own, "Build completed successfully (6 jobs).", ""], "Lake log or trace mismatch")
        lines = []
        for row, (n, col) in zip(own[1:], _positions(source, case, arm), strict=True):
            prefix = f"info: {mod}.lean:{n}:{col}: "
            _require(row.startswith(prefix), "diagnostic location")
            lines.append(row[len(prefix):])
        return metrics.read(case, arm, lines)
    except (KeyError, TypeError, IndexError, AttributeError, OSError, RecursionError) as exc:
        raise ValueError("malformed warm Lake evidence") from exc
