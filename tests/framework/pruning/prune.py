"""Replay one-deletion trials against a closed, source-derived package."""
from __future__ import annotations
import argparse
import dataclasses
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from framework_measure import WORD, profile, strip_comments  # noqa: E402

APP = "Theseus.Applications."
TEST = "tests.framework."
LIB = "Theseus.Library."
# Every import edge internal to a trial is rebound, including header-only
# imports in the clients. Declaration names and theorem statements are fixed.
SCAN = {
    "TrialTraversal": APP + "Seek.Traversal",
    "TrialScan": TEST + "WhileSearch",
    "TrialCursorOps": APP + "Seek.CursorOps",
    "TrialPointerOps": APP + "Seek.PointerOps",
    "TrialBody": APP + "Seek.Body",
    "TrialImplementationAt": APP + "Seek.ImplementationAt",
    "TrialImplementation": APP + "Seek.Implementation",
    "TrialCaller": APP + "SeekClient.Public",
    "TrialSeekLink": APP + "SeekLink",
    "TrialOriginalLink": APP + "SeekOriginalLink",
    "TrialSeekWitness": APP + "SeekWitness",
    "TrialSeekResults": APP + "SeekResults",
    "CheckOperation": TEST + "SearchBody",
    "CheckClient": TEST + "SearchClient",
    "CheckInterface": TEST + "SearchInterface",
}
UNIQUE = {
    "TrialOwnerTransfer": APP + "OwnerTransfer",
    "TrialRegistration": APP + "OwnerRegistration",
    **{"Trial"+s: APP+s for s in (
        "OwnerLaunchA", "OwnerLaunchB", "OwnerLaunch", "OwnerClientA", "OwnerClientB",
        "OwnerClientC", "OwnerClientLink", "OwnerClientCompat", "OwnerWitness")},
    "TrialWitness": LIB + "Unique.Witness",
    "TrialOwnerExact": APP + "OwnerExact",
    "CheckLaunch": TEST + "OwnerLaunchControls",
    "CheckOwnership": TEST + "Ownership",
}
PACKAGES = {"scan": SCAN, "unique": UNIQUE}


@dataclasses.dataclass(frozen=True)
class Entry:
    label: str
    module: str
    line: int
    remove: str
    failure: str = ""


# Stable ordering, frozen before the reported reconstruction trials.
ENTRIES = [
    Entry("init-shape", "TrialScan", 59,
          "    change (F w.first).blocks.size + (4*xs.length+3) ≤ 2^31\n", "Tactic `rewrite` failed"),
    Entry("suffix-shape", "TrialScan", 76, "      change Suffix w m i (x::xs) at suffix\n"),
    Entry("frame-shape", "TrialScan", 93, "    change Shift w.key F a u v b z at step\n"),
    Entry("step-size", "TrialScan", 113, "ops.size,", "omega could not prove"),
    Entry("exit-mode", "TrialScan", 117, "(mode := .object) ", "Application type mismatch"),
    Entry("stack", "TrialTraversal", 138, " (vs:=vs)"),
    Entry("cast", "TrialOwnerTransfer", 53, "(l := k) ", "synthesize implicit argument `l`"),
    Entry("other-items", "TrialOwnerTransfer", 56, "(ys := zs) "),
]
TIMEOUT = 45


def require(test, msg):
    if not test:
        raise ValueError(str(msg))


def write(path, value):
    with path.open("x") as out:
        json.dump(value, out, indent=2, sort_keys=True, ensure_ascii=False)
        out.write("\n")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source(module):
    return ROOT / (module.replace(".", "/") + ".lean")


def materialize(package, edits):
    aliases = {m: k for k, m in package.items()}
    files = {}
    for key, module in package.items():
        lines = source(module).read_text().splitlines(keepends=True)
        for edit in edits:
            if edit.module != key:
                continue
            i = edit.line - 1
            require(lines[i].count(edit.remove) == 1, edit.label)
            lines[i] = lines[i].replace(edit.remove, "")
        body = "".join(lines)
        files[key] = re.sub(r"^import ([\w.]+)$", lambda m: "import " + aliases.get(m[1], m[1]),
                            body, flags=re.M)
    return files


def edit_log(root, original, changed, edits):
    forward, reverse = [], []
    for key, before in original.items():
        after = changed[key]
        if before == after:
            continue
        a, b = before.splitlines(True), after.splitlines(True)
        file = key + ".lean"
        forward.extend(difflib.unified_diff(a, b, file, file))
        reverse.extend(difflib.unified_diff(b, a, file, file))
        # Independently apply the reverse byte edits at their original sites.
        prior = before.splitlines(True)
        for edit in sorted((e for e in edits if e.module == key), key=lambda e: e.line):
            row = prior[edit.line - 1]
            pos = sum(map(len, prior[:edit.line - 1])) + row.index(edit.remove)
            after = after[:pos] + edit.remove + after[pos:]
        require(after == before, "irreversible edit")
    (root / "remove.diff").write_text("".join(forward))
    (root / "restore.diff").write_text("".join(reverse))


def execute(folder, env, name, args, artifact=None):
    record = {"args": args, "cwd": str(ROOT), "leanPath": env["LEAN_PATH"],
              "timeoutSeconds": TIMEOUT, "load": os.getloadavg(), "start": time.time_ns()}
    stamp = folder / (name + ".time")
    log = folder / (name + ".log")
    with log.open("xb") as stream:
        start = time.monotonic_ns()
        proc = subprocess.Popen(["/usr/bin/time", "-f", "%U %S %M", "-o", str(stamp), *args],
                                cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                start_new_session=True)
        try:
            proc.wait(timeout=TIMEOUT)
            timeout = False
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            timeout = True
        record.update(elapsedNs=time.monotonic_ns() - start, timeout=timeout,
                      status=proc.returncode)
    if not timeout:
        user, system, peak = stamp.read_text().splitlines()[-1].split()
        record.update(userSeconds=float(user), systemSeconds=float(system), peakKiB=int(peak))
    output = log.read_text()
    record.update(log=sha(log), **profile(output))
    if artifact and artifact.is_file():
        record.update(artifact=sha(artifact), bytes=artifact.stat().st_size)
    trace = folder / (name + ".profile")
    if trace.exists():
        record.update(heartbeatTrace=sha(trace))
    write(folder / (name + ".json"), record)
    require(not timeout, f"timeout {name}")
    return record, output


def compile_one(root, env, module, text, failure=""):
    file, obj = root / (module+".lean"), root / (module+".olean")
    file.write_text(text)
    opts = ["--profile", "-Dtrace.profiler=true", "-Dtrace.profiler.useHeartbeats=true",
            "-Dtrace.profiler.threshold=100000",
            "-Dtrace.profiler.output=" + str(root / (module+".profile"))]
    rec, out = execute(root, env, module,
                       ["lean", "-j1", "-R", str(root), *opts, "-o", str(obj), str(file)], obj)
    if failure:
        require(rec["status"] == 1 and failure in out and not obj.exists(),
                (module, "expected rejection", failure, out[-800:]))
    else:
        require(rec["status"] == 0 and obj.exists(), (module, out[-1400:]))
    return [json.loads(line) for line in out.splitlines() if line.startswith('{"')]


def replay(root, env, modules):
    row, text = execute(root, env, "kernel", ["leanchecker", "-v", *modules])
    require(row["status"] == 0 and sorted(re.findall(r"^replaying (\S+)$", text, re.M))
            == sorted(modules), text[-1000:])


def integrity(package, edits, texts):
    """Admit only the pinned byte deletions, never changes to surrounding claims."""
    require(len(edits) == len(set(edits)) and all(e in ENTRIES for e in edits),
            "unregistered deletion")
    for name, original in materialize(package, []).items():
        expected = original.splitlines(True)
        for item in edits:
            if item.module != name:
                continue
            line = expected[item.line - 1]
            left, marker, right = line.partition(item.remove)
            require(marker and marker not in right, "ambiguous edit")
            expected[item.line - 1] = left + right
        require(texts[name] == "".join(expected), "changed observable or input in " + name)
    require(texts.keys() == package.keys(), "module drift")


def negative(root, env, package, files, edits):
    wrong = dict(files)
    mod, old, new = (("TrialScan", "tests w.key xs) (fun", "0) (fun") if package is SCAN
                     else ("TrialOwnerLaunch", "(· = 42)", "(· = 43)"))
    require(wrong[mod].count(old) == 1, "missing observation")
    wrong[mod] = wrong[mod].replace(old, new)
    try:
        integrity(package, edits, wrong)
    except ValueError as err:
        require(str(err).startswith("changed observable"), "wrong rejection")
        write(root / "observable.json", {"rejected": str(err), "from": old, "to": new})
    else:
        raise ValueError("accepted observable mutation")
    if package is SCAN:
        text = files["TrialScan"]
        bad = text.replace("rank a := a.2.length", "rank _ := 0").replace(
            "exact Nat.lt_succ_self _", "change (0:Nat) < 0")
        compile_one(root, env, "StuckRank", bad, "0 < 0")
        missing = """    cases step with
    | skip _ _ _ _ miss =>
      simp only [search,Method.padded_size,ops.size,tests,miss,↓reduceIte]
      omega"""
        require(text.count(missing) == 1, "missing charge control")
        bad = text.replace(missing, "    cases step\n    simp only [search,Method.padded_size,ops.size,tests]")
        compile_one(root, env, "MissingCharge", bad, "case vc.«while.cost».cost")
    else:
        compile_one(root, env, "Rogue", """import TrialRegistration
@[cpp_operation] def indirectMove := @Theseus.Applications.Owning.move
""")
        compile_one(root, env, "Layer", "import Rogue\n")
        # The malicious label is unused by the theorem bodies in this module.
        compile_one(root, env, "Smuggled", "import Layer\n" + (HERE/"UniqueAudit.lean").read_text(),
                    "registration drift in cpp_operation")


def receipt(rows, scan):
    result = {}
    for item in rows:
        if "registry" in item:
            result[item["registry"]] = item["entries"]
        if "module" in item:
            exports = {decl["name"]: [decl["typeHash"], decl["typeNodes"]]
                       for decl in item["declarations"] if "._" not in decl["name"]}
            result[item["module"]] = {"imports": item["imports"], "exports": exports}
    if scan:
        labels = ("phase initiation footprint initialValue initialCost room guard body "
                  "preservation frame progress result cost exit cleanup finalCost").split()
        require(len(scan) == 18 and scan[0]["generated"] == 16 and
                scan[0]["rule"] == "Theseus.Framework.VC.Plan.run" and
                [r["attempt"] for r in scan[2:]] == ["while."+s for s in labels],
                "changed VC coverage")
        result["VC"] = scan
    return result


def trial(case, env, task, name, edits, baseline=None):
    print(case.name, task, name, flush=True)
    root = case / task / name
    root.mkdir(parents=True)
    env = dict(env, LEAN_PATH=str(root)+":"+env["LEAN_PATH"], TMPDIR=str(root))
    package = PACKAGES[task]
    files = materialize(package, edits)
    integrity(package, edits, files)
    edit_log(root, materialize(package, []), files, edits)
    write(root/"budget.json", {"edits":[dataclasses.asdict(e) for e in edits],
                              "stages":list(files), "timeoutSecondsPerStage":TIMEOUT,
                              "workers":1, "maxAttemptsPerStage":1,
                              "options":"unchanged source limits"})
    scan = []
    expected = next((e for e in edits if e.failure), None)
    for i, (module, text) in enumerate(files.items()):
        reject = expected and expected.module == module
        log = compile_one(root, env, module, text, expected.failure if reject else "")
        if reject:
            require(len(edits) == 1, "required hint in union")
            write(root/"rejected.json", {"module":module, "cause":expected.failure,
                                         "blocked":list(files)[i+1:]})
            return None
        if module == "TrialScan":
            scan = log
    compile_one(root, env, "KernelDeps", source(TEST+"KernelDeps").read_text())
    compile_one(root, env, "PruneAudit", (HERE/"PruneAudit.lean").read_text())
    audit = task.title()+"Audit"
    rows = compile_one(root, env, audit, (HERE/(audit+".lean")).read_text())
    report = receipt(rows, scan)
    require(all(n in report for n in package if n.startswith("Trial")), "unaudited module")
    write(root/"receipt.json", report)
    if baseline is not None:
        require(report == baseline, "changed type, imports, registration or condition coverage")
    negative(root, env, package, files, edits)
    replay(root, env, list(files))
    integrity(package, edits, {k:(root/(k+".lean")).read_text() for k in files})
    return report


def sources():
    for mod, tag in [("Search", "search"), ("Unique", "unique_int")]:
        flags = (["--include", "examples/library", "--instantiate", "examples/library/search_selection.cpp"]
                 if mod == "Search" else [])
        header = "examples/library/" + tag + ".hpp"
        yield header, LIB+mod+".Library", LIB+mod+".library", ["--library", *flags]
        targets = ([("examples/library/search_cursor.cpp", "Cursor", "cursor"),
                    ("examples/library/search_pointer.cpp", "Pointer", "pointer"),
                    ("tests/framework/search_guarded.cpp", "SeekGuarded", "guardedProgram")]
                   if mod == "Search" else
                   [("examples/library/unique_"+s+".cpp", m, n) for s, m, n in
                    [("a", "ProgramA", "programA"), ("b", "ProgramB", "programB"),
                     ("interleaved", "Interleaved", "interleaved")]])
        for src, program, name in targets:
            prefix, ns = (APP, APP+"SeekClient.") if program == "SeekGuarded" else (LIB+mod+".",)*2
            yield src, prefix+program, ns+name, ["--link", header, *flags]


def inputs():
    """Conservatively pin transitive source and object inputs, including
    registration-only imports. Selected modules themselves are always fresh."""
    paths = [ROOT/p for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                            "scripts/framework_measure.py", ".lake/build/bin/theseus",
                            "tests/framework/KernelDeps.lean", "examples/library/search_selection.cpp")]
    paths.extend([HERE/"prune.py", *sorted(HERE.glob("*.lean"))])
    pending = []
    for pkg in PACKAGES.values():
        pending.extend(pkg.values())
    for src, mod, _, _ in sources():
        paths.append(ROOT/src)
        pending.append(mod)
    seen = set()
    selected = set(SCAN.values()) | set(UNIQUE.values())
    while pending:
        mod = pending.pop()
        if mod in seen:
            continue
        seen.add(mod)
        file = source(mod)
        paths.append(file)
        if mod not in selected:
            paths.append(ROOT/".lake/build/lib/lean"/file.relative_to(ROOT).with_suffix(".olean"))
        for imp in re.findall(r"^(?:public )?import (Theseus(?:\.[\w]+)*)\s*$",
                              file.read_text(), flags=re.M):
            if imp in selected:
                require(mod in selected, f"uncovered consumer {mod} imports {imp}")
            pending.append(imp)
    return {str(p.relative_to(ROOT)):sha(p) for p in sorted(set(paths))}


def start(case):
    case.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH="", TMPDIR=str(case))
    env["LEAN_PATH"] = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                             cwd=ROOT, env=env, text=True).strip()
    env["LEAN_PATH"] = os.pathsep.join(filter(None,env["LEAN_PATH"].split(os.pathsep)))
    frozen = inputs()
    write(case/"inputs.json", frozen)
    write(case/"design.json", {"packages":PACKAGES,"entries":[dataclasses.asdict(e) for e in ENTRIES],
        "lean":subprocess.check_output(["lean","--version"],cwd=ROOT,text=True).strip(),
        "threads":1,"timeoutSecondsPerStage":TIMEOUT,"searchPath":env["LEAN_PATH"]})
    for src, module, name, args in sources():
        record, log = execute(case, env, "import-"+module.split(".")[-2]+"-"+module.split(".")[-1],
            [".lake/build/bin/theseus", "import", src, str(source(module).relative_to(ROOT)),
             "--name", name, *args])
        require(record["status"] == 0, log)
    decisions = {}
    for task, package in PACKAGES.items():
        baseline = trial(case, env, task, "original", [])
        accepted = []
        required = {}
        for e in ENTRIES:
            if e.module not in package:
                continue
            outcome = trial(case, env, task, e.label, [e], baseline)
            if outcome is None:
                required[e.label] = e.failure
            else:
                accepted.append(e)
        require(required and accepted, task)
        decisions[task] = {"retainedHints":required,"removedHints":[e.label for e in accepted]}
    # No singleton is promoted without one fresh, combined reconstruction of
    # both closed packages. They have disjoint name spaces and search paths.
    for task in PACKAGES:
        selected = decisions[task]["removedHints"]
        baseline = json.loads((case/task/"original"/"receipt.json").read_text())
        trial(case, env, task, "retained-union", [e for e in ENTRIES if e.label in selected], baseline)
    require(frozen == inputs(), "input dependency drift")
    write(case/"accepted.json", decisions)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="new directory outside the checkout")
    args = parser.parse_args()
    require(not args.out.resolve().is_relative_to(ROOT), "use an external output path")
    start(args.out.resolve())
