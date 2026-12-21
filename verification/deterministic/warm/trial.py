"""Exercise only two current proof modules over a pinned, already built Lean support path."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import sources as src
from sources import HERE, LIB, ROOT, NAMES, CASES, require

SUPPORT = ("GetterData", "ReceiptProfiles", "ReuseCount", "ReuseReset", "Observers")
INSPECT = ROOT / "scripts/ReplayInventory.lean"
# These modules and any dependent modules must stay off the support path.
BLOCKED = {*NAMES, "GetterExport", "OldGetter", "MaintenanceLink", "Retained",
           "ReceiptCount", "ReceiptReset", "ReceiptExport", "MaintenanceTrace", "EditInputs"}


def sha(data):
    return sha256(data).hexdigest()


def digest(path):
    return sha(path.read_bytes())


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(data if isinstance(data, bytes) else data.encode())


def job(logs, tag, cwd, args, **extra):
    env = {k: os.environ[k] for k in ("PATH", "HOME")}
    env.update(LEAN_NUM_THREADS="1", LC_ALL="C.UTF-8",
               ELAN_TOOLCHAIN=(ROOT / "lean-toolchain").read_text().strip(), **extra)
    record = dict(cwd=str(cwd), args=list(map(str, args)), env=env, timeout=240)
    write(logs / (tag + ".cmd"), encode(record))
    start = time.monotonic_ns()
    child = subprocess.run(args, env=env, cwd=cwd, capture_output=True, timeout=240)
    record.update(code=child.returncode, elapsedNs=time.monotonic_ns() - start)
    for channel in ("stdout", "stderr"):
        data = getattr(child, channel)
        record[channel] = sha(data)
        write(logs / (tag + "." + channel), data)
    write(logs / (tag + ".status"), encode(record))
    require(child.returncode == 0, f"{tag} failed, see {logs}")
    return child.stdout.decode(), child.stderr.decode()


def prepared(logs, root):
    paths = os.environ["LEAN_PATH"].split(os.pathsep)
    require(paths and all(Path(p).is_absolute() and Path(p).is_dir() for p in paths), "support path")
    modules = {}
    for mod in SUPPORT:
        lines, err = job(logs, "imports-" + mod, ROOT, ["lean", "-j1", "--run", INSPECT,
                        "--closure", mod], LEAN_PATH=os.environ["LEAN_PATH"])
        require(not err, "import diagnostics")
        for line in lines.splitlines():
            name, loc = line.split("\t")
            require(name not in BLOCKED and re.fullmatch(r"[A-Za-z0-9_'.]+", name), "forbidden import")
            require(modules.setdefault(name, loc) == loc, "inconsistent module " + name)
    sysroot = Path(modules["Init"]).parent
    inventory = {}
    for name, loc in sorted(modules.items()):
        rel = name.replace(".", "/")
        file = Path(loc)
        require(file.is_absolute() and file.as_posix().endswith("/" + rel + ".olean"), "module path")
        if file.is_relative_to(sysroot):
            continue
        for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
            part = file.with_name(file.stem + suffix)
            if part.is_file():
                data = part.read_bytes()
                dest = rel + suffix
                write(root / LIB / dest, data)
                inventory[dest] = dict(path=str(part), sha256=sha(data))
    require(all(name + ".olean" in inventory for name in SUPPORT), "incomplete staging")
    return inventory


def inputs(inventory):
    # A shared Lake dependency for the pinned external closure. A change
    # invalidates every dependent consumer, even if its source is identical.
    fingerprint = sha(encode(inventory))
    return f'def editSupportIdentity : String := "{fingerprint}"\n'


def consumer(case, arm, payloads):
    # Lake cannot find files opened by elaborators via getFileName. Commit
    # their exact byte identities in the source of the affected module.
    expected = {case.lower() + ".json", case.lower() + ".dag.json",
                "getter" + CASES[case][0] + ".dag.json"} if arm == "subproof" else set()
    require(set(payloads) == expected, "consumer sidecar set")
    header = "".join(f"-- {name} SHA256 {sha(payloads[name])}\n" for name in sorted(expected))
    return (header + src.version(case, arm)).encode()


def check_support(root, pins, built):
    base = root / LIB
    require((root / "EditInputs.lean").read_text() == inputs(pins), "changed dependency stamp")
    require((root / "lakefile.toml").read_text() == src.TOML and
            (root / "lean-toolchain").read_bytes() == (ROOT / "lean-toolchain").read_bytes(), "build inputs")
    files = set()
    for p in base.rglob("*"):
        require(not p.is_symlink(), "indirect support")
        if p.is_file() and p.name.endswith((".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")):
            files.add(p.relative_to(base).as_posix())
    require(files == set(pins) | {m + ".olean" for m in built}, "unexpected Lake objects")
    for filename, row in pins.items():
        require(digest(base / filename) == row["sha256"], "changed dependency " + filename)


def build(logs, tag, root, mod):
    out, err = job(logs, tag, root, ["lake", "-v", "build", "+" + mod + ":olean"])
    return out + err


def prepare(work):
    root = work / "original"
    root.mkdir()
    logs = work / "prepare"
    pins = prepared(logs, root)
    write(logs / "support.json", encode(pins))
    write(root / "lean-toolchain", (ROOT / "lean-toolchain").read_bytes())
    write(root / "lakefile.toml", src.TOML)
    write(root / "EditInputs.lean", inputs(pins))
    check_support(root, pins, [])
    build(logs, "dependency", root, "EditInputs")
    for case in CASES:
        name = "Measured" + case
        write(root / (name + ".lean"), consumer(case, "original", {}))
        build(logs, name, root, name)
    check_support(root, pins, ["EditInputs", *NAMES])
    return root


def export_nodes(work, root):
    data = work / "nodes"
    data.mkdir()
    logs = work / "export"
    for case in CASES:
        path = data / ("Export" + case + ".lean")
        write(path, src.exporter(case))
        out, err = job(logs, case, data, ["lean", "-j1", "-DElab.async=false", path],
                       LEAN_PATH=str(root / LIB), THESEUS_ORIGINAL=case.lower())
        report = json.loads(out)
        name = case.lower()
        require(not err and report["owner"] == "Measured" + case and
                report["parent"] == CASES[case][4] + ".exchanged" and
                report["bytes"] == (data / (name + ".dag.json")).stat().st_size and
                (data / (name + ".json")).read_bytes() == (src.SRC / (name + ".json")).read_bytes(),
                "wrong node " + name)


def export_getters(work, root):
    data = work / "getters"
    data.mkdir()
    path = data / "ExportGetter.lean"
    write(path, (HERE / path.name).read_bytes())
    out, err = job(work / "export", "getters", data, ["lean", "-j1", "-DElab.async=false", path],
                   LEAN_PATH=str(root / LIB))
    require(not err and len(out.splitlines()) == 2, "unexpected getter response")
    for line in out.splitlines():
        require(json.loads(line)["schema"] == "theseus.getter-export/1", "getter schema")


def payloads(data, case):
    letter, stem = CASES[case][0], case.lower()
    files = [data / "nodes" / (stem + ext) for ext in (".json", ".dag.json")]
    files.append(data / "getters" / ("getter" + letter + ".dag.json"))
    return {p.name: p.read_bytes() for p in files}


def install(path, case, arm, data):
    name = "Measured" + case
    modules = path / LIB
    proof = path / (name + ".lean")
    require(proof.read_bytes() == consumer(case, "original", {}), "wrong prior proof")
    proposed = payloads(data, case) if arm == "subproof" else {}
    for filename, content in proposed.items():
        write(path / filename, content)
        if filename == case.lower() + ".dag.json":
            write(modules / filename, content)
    proof.write_bytes(consumer(case, arm, proposed))


def manifest(root):
    return {p.relative_to(root).as_posix(): digest(p) for p in sorted(root.rglob("*")) if p.is_file()}


def edited(work, initial, data, arm):
    old, root = initial / "original", work / arm
    logs = work / (arm + "-logs")
    pins = json.loads((initial / "prepare/support.json").read_bytes())
    check_support(old, pins, ["EditInputs", *NAMES])
    before = manifest(old)
    shutil.copytree(old, root)
    require(manifest(root) == before, "unequal pre-edit copy")
    write(logs / "before.json", encode(before))
    for case in CASES:
        install(root, case, arm, data)
    for mod in NAMES:
        build(logs, mod, root, mod)
    check_support(root, pins, ["EditInputs", *NAMES])
    write(logs / "after.json", encode(manifest(root)))
    return root


def audit_inputs(root, arm):
    proofs = {"Check" + case: src.probe.audit(case).encode() for case in CASES}
    template = (src.OBS / "GetterAudit.lean").read_text()
    if arm == "subproof":
        proofs["Retained"] = (src.TESTS / "proofdata/Retained.lean").read_bytes()
        for case in CASES:
            filename = "getter" + CASES[case][0] + ".dag.json"
            proofs[filename] = (root / filename).read_bytes()
        proofs["GetterAudit"] = template.encode()
    else:
        # Keep the same links and their controls. Direct elaboration has
        # no serialized observer to inspect. The Check modules inspect the
        # actual dependency graph of each observer and its parent instead.
        end = "end Maintenance\n"
        proofs["GetterLinks"] = (template.split(end)[0] + end + """
open Lean Theseus Theseus.Tests
set_option maxHeartbeats 16000000 in
run_meta do
  let env ← getEnv
  checkPass env [``Maintenance.linksA] [``Observers.retainedB]
    [``Observers.retainedA,``Maintenance.twice,``Pair.editA]
  checkPass env [``Maintenance.linksB] [``Observers.retainedA]
    [``Observers.retainedB,``Maintenance.twice,``Pair.editB]
""").encode()
    return proofs


def replay(logs, cwd, path, modules):
    out, err = job(logs, "replay", cwd, ["leanchecker", "-v", *modules], LEAN_PATH=path)
    require(not err and sorted(out.splitlines()) == sorted("replaying " + m for m in modules),
            "missing or extra replay acknowledgement")


def audit(work, root, arm):
    out = work / (arm + "-checks")
    out.mkdir()
    logs = work / (arm + "-audit")
    modules = list(NAMES)
    path = os.pathsep.join([str(out), str(root / LIB), os.environ["LEAN_PATH"]])
    for mod, data in audit_inputs(root, arm).items():
        if mod.endswith(".json"):
            write(out / mod, data)
            continue
        file = out / (mod + ".lean")
        write(file, data)
        stdout, stderr = job(logs, mod, out, ["lean", "-j1", "-DElab.async=false",
            "-R", out, "-o", out / (mod + ".olean"), file], LEAN_PATH=path)
        require(not stderr and "sorryAx" not in stdout and "warning:" not in stdout, "unexpected diagnostics")
        modules.append(mod)
    replay(logs, out, path, modules)


def same_goals(logs, base):
    for case, (side, _, _, _, ns, _, _) in CASES.items():
        name = "Measured" + case
        targets = [ns + ".exchanged", "Observers.retained" + side]
        paths = [base / arm / LIB / (name + ".olean") for arm in ("direct", "subproof")]
        out, err = job(logs, "same-" + case, ROOT, ["lean", "-j1", "--run",
                       HERE.parent / "stress/Judgments.lean", *paths, *targets])
        require(not err and out.splitlines() == targets, "changed goal")


def run(work):
    from review import review
    require(Path.cwd() == ROOT and not work.is_relative_to(ROOT), "use the project root and external output")
    work.mkdir()
    original = prepare(work)
    replay(work / "prior", original, str(original / LIB), ["EditInputs", *NAMES])
    export_nodes(work, original)
    export_getters(work, original)
    for arm in ("direct", "subproof"):
        edited(work, work, work, arm)
    same_goals(work / "compare", work)
    for arm in ("direct", "subproof"):
        audit(work, work / arm, arm)
    write(work / "report.json", encode(review(work, work, work, work)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    run(parser.parse_args().work.resolve())
