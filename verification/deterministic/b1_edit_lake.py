"""Read the measured Lake module only, leaving setup, audit and proof checks to their owners."""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
try:
    from b1_edit import key, need
finally:
    sys.path.pop(0)


def load_warm():
    """Import before starting workers. The legacy tools share flat names with other readers."""
    sources = {
        "warm": "bound whole check_whole check_ranked buildlog metrics ranked trial sources jobcost",
        "pair": "generate edits",
        "choice": "check check_observer retained probe observer reopen",
        "editor": "snapshots lsp",
        "maintenance": "envelope",
    }
    wanted = {m: HERE / root / (m + ".py") for root, names in sources.items() for m in names.split()}
    saved = {m: sys.modules[m] for m in wanted if m in sys.modules}
    paths, bytecode = sys.path.copy(), sys.dont_write_bytecode
    try:
        for name in wanted:
            sys.modules.pop(name, None)
        sys.path[:0] = [str(HERE / root) for root in sources]
        import bound
        import buildlog
        import edits
        for name, path in wanted.items():
            need(Path(sys.modules[name].__file__).resolve() == path, "unexpected edit import " + name)
        return bound, buildlog, edits
    finally:
        sys.path[:] = paths
        sys.dont_write_bytecode = bytecode
        for name in wanted:
            sys.modules.pop(name, None)
        sys.modules.update(saved)


def messages(stdout, trace, name, command, source, layout, resolve):
    """Accept one new final build, never a replay of the edited module."""
    lines = stdout.split("\n")
    header = re.compile(rf"ℹ \[6/6\] Built {name} \([0-9]+(?:ms|(?:\.[0-9])?s)\)")
    built, = [i for i, line in enumerate(lines) if header.fullmatch(line)]
    need(built > 0 and all(f" Replayed {name} " not in line and f" Built {name} " not in line
                           for line in lines[:built]), "repeated module")
    entries = trace["log"]
    need(trace["synthetic"] is False and trace["schemaVersion"] == "2025-09-10"
         and entries[0] == {"level": "trace", "message": command}, "module trace")
    expected, diagnostics = [], []
    proof_seen = False
    for kind, start, end in layout:
        copies = 1 + int((kind == "proof" and not proof_seen and resolve)
                         or kind == "Lean.Parser.Command.printAxioms")
        proof_seen |= kind == "proof"
        expected.extend([(start if kind == "proof" else start - len(b"cost_cmd "), end)] * copies)
    pattern = re.compile(rf"{name}\.lean:([1-9][0-9]*):([0-9]+): (.+)")
    chunks = source.decode().splitlines(keepends=True)
    for item, (start, stop) in zip(entries[1:], expected, strict=True):
        m = pattern.fullmatch(item["message"])
        need(item == {"level": "info", "message": item["message"]} and m, "module diagnostic")
        i, col = int(m[1])-1, int(m[2])
        need(i < len(chunks) and col <= len(chunks[i].rstrip("\r\n")), "diagnostic position")
        at = len(("".join(chunks[:i])+chunks[i][:col]).encode())
        need(start <= at < stop, "diagnostic outside command")
        diagnostics.append(m[3])
    need(lines[built+1:] == [*(r["level"] + ": " + r["message"] for r in entries),
                              "Build completed successfully (6 jobs).", ""], "Lake log mismatch")
    return "\n".join(diagnostics)


def compile_command(lake, root, lean, name):
    """Reconstruct from approved paths only, including for the replayed log."""
    lib, ir = root / lake.LIB, root / lake.IR
    return (f".> LEAN_PATH={lib} {lean} -j1 -DElab.async=false {root}/{name}.lean "
            f"-o {lib}/{name}.olean -i {lib}/{name}.ilean -c {ir}/{name}.c "
            f"--setup {ir}/{name}.setup.json --json")


def cold_trace(lake, check, package, name, command):
    """Fresh counterpart to warm.buildlog._trace. The arm checks the full tree and cold absence."""
    lib, ir = package / lake.LIB, package / lake.IR
    trace = check.read(lib / (name + ".trace"))
    dependency = name == "EditInputs"
    imports = {} if dependency else {"EditInputs": [[str(lib / "EditInputs.olean")]]}
    setup = dict(plugins=[], dynlibs=[], options={}, package="theseusEdit", name=name,
                 isModule=False, importArts=imports)
    need(key(check.read(ir / (name + ".setup.json"))) == key(setup), "fresh setup " + name)
    # Lake fingerprints are opaque metadata. SHA-256 and the actual source, object and
    # payload sets are checked separately by b1_edit_arm.check and b1_edit_lake.read.
    fp, nil = lake._fingerprint, lake.NIL
    deps = nil
    if not dependency:
        _, [_, [_, [_, [_, imported]]]] = trace["inputs"][0]
        deps = [["EditInputs transitive imports (legacy)", nil], ["EditInputs:importAllArts", fp(imported)]]
    libs = ["import dynlibs", "package external libraries", "module dynlibs", "module plugins"]
    inputs = [
        ["deps", [[f"theseusEdit/{name}:extraDep", "3bbcb9642bf89ff6"], ["imports", deps]]],
        ["libs", [[item, nil] for item in libs]],
        [lake.VERSION, "485c9e081f019b16"], [str(package / (name + ".lean")), fp(trace["inputs"][3][1])],
        ["options", nil], ["isModule: false", "feefd2a0d3a1847e"],
        ["Module.name: " + name, lake.NAMES[name]], ["Package.id?: (some theseusEdit)", "3bc5cc3a8ba9b3f9"],
        ["Module.leanArgs: #[-j1, -DElab.async=false]", "51a3ec7fa20ddf4f"]]

    def output(folder, suffix):
        return fp((folder / (name + suffix + ".hash")).read_bytes().decode("ascii")) + suffix

    outputs = dict(m=False, o=[output(lib, ".olean")], i=output(lib, ".ilean"), c=output(ir, ".c"))
    log = [dict(level="trace", message=command)]
    if not dependency:
        log.extend(dict(level="info", message=item["message"]) for item in trace["log"][1:])
    need(key(trace) == key(dict(schemaVersion="2025-09-10", synthetic=False, log=log,
                                outputs=outputs, inputs=inputs, depHash=fp(trace["depHash"]))),
         "fresh trace " + name)
    return [row["level"] + ": " + row["message"] for row in log]


def cold_job(stdout, command):
    """Standalone +EditInputs:olean, before the clean arm's before.json snapshot."""
    rows = stdout.split("\n")
    need(len(rows) == 7 and re.fullmatch(r"ℹ \[3/3\] Built EditInputs \([0-9]+(?:ms|(?:\.[0-9])?s)\)", rows[3])
         and rows == ["✔ [0/3] Ran job computation", "✔ [1/3] Ran theseusEdit:extraDep",
                      "✔ [2/3] Ran theseusEdit/EditInputs:extraDep", rows[3], "trace: " + command,
                      "Build completed successfully (3 jobs).", ""], "cold dependency log")


def measured_job(stdout, name, command, rebuilt):
    """Both clean and warm replay just the one dependency and rebuild the measured parent."""
    rows = stdout.split("\n")
    need(len(rows) > 7 and re.fullmatch(rf"ℹ \[6/6\] Built {name} \([0-9]+(?:ms|(?:\.[0-9])?s)\)", rows[7])
         and rows == ["✔ [0/6] Ran job computation", "✔ [1/6] Ran theseusEdit:extraDep",
                      f"✔ [2/6] Ran theseusEdit/{name}:extraDep", "✔ [3/6] Ran theseusEdit/EditInputs:extraDep",
                      "ℹ [4/6] Replayed EditInputs", "trace: " + command, "✔ [5/6] Ran EditInputs:irArts",
                      rows[7], *rebuilt, "Build completed successfully (6 jobs).", ""], "measured build log")


def inventory(owner, before, after, measured, original):
    """Use the existing trial manifests. Clean has no earlier measurement or cloned answer."""
    for rel, digest in measured.items():
        need(after[rel] == digest, "edited artifact " + rel)
        if owner["arm"] == "clean":
            need(rel not in before, "prior answer in clean arm")
        else:
            need(before[rel] == original[rel] and original[rel] != digest, "prior or unchanged " + rel)


def read(owner, run, package, logs, exports, *, modules=None):
    """Paths come from a trusted supervisor with an immutable, separately verified baseline."""
    bound, lake, _ = modules if modules is not None else load_warm()
    successful = bound.ranked.trial.jobcost.successful
    check = bound.reader
    for path in (run, package, logs, exports):
        need(isinstance(path, Path) and path.is_absolute() and path.resolve(strict=True) == path
             and path.is_dir() and not path.is_relative_to(bound.src.ROOT), "external directory")
    for path in (package, logs):
        need(path.is_relative_to(run / owner["directory"]), "crossed arm directory")
    need(exports.is_relative_to(run / owner["ownerDirectory"]), "wrong baseline directory")
    name, mode = owner["module"], owner["mode"]
    case, = [t for t in bound.CASES if "Measured" + t.name == name]
    files = bound.w.proposals(exports, case, mode)
    expected = {p.name for p in files}
    known = {case.name.lower() + ext for ext in [".json", ".dag.json"]} | {"getter" + case.side + ".dag.json"}
    need({leaf for leaf in known if (package / leaf).exists() or (package / leaf).is_symlink()}
         == expected, "arm payload set")
    for f in files:
        need(check.digest(package / f.name) == check.digest(f), "sidecar mismatch")
    header = "".join(f"-- {p.name} SHA256 {check.digest(p)}\n" for p in sorted(files))
    source = (header + bound.w.wrap(bound.parent(case, mode))).encode()
    need((package / (name + ".lean")).read_bytes() == source, "bound module")
    need((package / "lakefile.toml").read_text() == bound.src.TOML, "Lake options")
    status_file = logs / (name + ".status")
    status = check.read(status_file)
    cmd, _ = successful(check.read(logs / (name + ".cmd")), status, measured=True)
    stdout, lean = lake._job(package, logs, name)
    lib = package / lake.LIB
    before, after = (check.read(logs / (kind + ".json")) for kind in ("before", "after"))
    rels = [name + ".lean", *(str(lake.LIB / (name + ext)) for ext in (".olean", ".trace"))]
    measured = {f: check.digest(package / f) for f in rels}
    original = {}
    cold = owner["arm"] == "clean"
    prior = exports / "original"
    dep = compile_command(lake, package if cold else prior, lean, "EditInputs")
    command = compile_command(lake, package, lean, name)
    if cold:
        cold_job((logs / "EditInputs.stdout").read_bytes().decode(), dep)
        cold_trace(lake, check, package, "EditInputs", dep)
        rebuilt = cold_trace(lake, check, package, name, command)
    else:
        original = {f: check.digest(prior / f) for f in rels}
        _, dependency = lake._trace(package, "EditInputs", lean, before, after)
        _, rebuilt = lake._trace(package, name, lean, before, after)
        need(dependency == ["trace: " + dep], "replayed dependency origin")
    measured_job(stdout, name, dep, rebuilt)
    inventory(owner, before, after, measured, original)
    trace = check.read(lib / (name + ".trace"))
    log = messages(stdout, trace, name, command, source, check.layout(case, source), mode != "subproof")
    view = check.measure(case, mode, source, log)
    return dict(role=key(owner), status=check.digest(status_file), usage=status["usage"],
                before=key(before), after=key(after),
                source=check.digest(package / (name + ".lean")), environment=key(cmd["env"]),
                policy=list(case.rules)*len(case.ordinals), view=view)
