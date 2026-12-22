"""Isolated one-arm producer for the public Count and Reset reservations."""
import argparse
from hashlib import sha256, file_digest
import os
from pathlib import Path
import re
import shutil
import sys
from time import monotonic_ns

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
try:
    from b1_edit import ARMS, CASES, MODE, PASSES, TRIALS, key, need
    import b1_edit_lake as lake
finally:
    sys.path.pop(0)

_warm = lake.load_warm()
bound, _, edits = _warm

t = bound.ranked.trial
ROOT = bound.src.ROOT
SELF = "verification/deterministic/b1_edit_arm.py"
SCHEMA = "theseus.b1-edit-arm/1"
LIB = Path(".lake/build/lib/lean")
IR = Path(".lake/build/ir")
EXTRAS = {"RankCount", "RankReset", "BoundCount", "BoundReset", "BindingRead", "ModuleCost"}


def same(x, y, msg):
    need(t.encode(x) == t.encode(y), msg)


def digest(f):
    need(f.is_file() and f.stat().st_nlink == 1 and f.resolve(strict=True) == f, "indirect file " + str(f))
    with f.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def tree(folder):
    need(folder.is_dir() and folder.resolve(strict=True) == folder, "input directory")
    files = {}
    for f in sorted(folder.rglob("*")):
        need(not f.is_symlink(), "indirect tree")
        if not f.is_dir():
            files[f.relative_to(folder).as_posix()] = digest(f)
    return files


def load(path):
    digest(path)
    value = bound.reader.read(path)
    need(path.read_bytes() == t.encode(value), "noncanonical " + path.name)
    return value


def request(row, case, trial, output, arm):
    need(row in ARMS and arm in ARMS[row] and case in CASES and output in PASSES
         and type(trial) is int and trial in TRIALS, "unregistered arm")
    arms = ARMS[row] if trial % 2 else ARMS[row][::-1]

    def identity(a):
        return key(dict(row=row, case=case, edit=None, history=None, size=None, trial=trial,
                        protocol="paired", arm=a, order=arms.index(a), output=output))

    current, prior = identity(arm), identity(arms[0])
    return dict(row=row, case=case, trial=trial, output=output, arm=arm, key="slot/" + current,
                owner="slot/" + prior, module="Measured" + CASES[case], mode=MODE[arm],
                directory="edit-" + current, ownerDirectory="edit-" + prior)


def environment():
    tool = (ROOT / "lean-toolchain").read_text().strip()
    name = tool.replace("/", "--").replace(":", "---")
    elan = Path.home() / ".elan"
    need(Path(os.environ.get("ELAN_HOME", elan)).resolve() == elan, "edit toolchain location")
    prefix = elan / "toolchains" / name / "bin"
    return dict(HOME=str(Path.home()), PATH=f"{prefix}:/usr/bin:/bin", LEAN_NUM_THREADS="1",
                ELAN_TOOLCHAIN=tool, LC_ALL="C.UTF-8")


def paths(run, r):
    need(run.is_absolute() and run.resolve() == run and not run.is_relative_to(ROOT)
         and not re.search(r"[:\\\s]", str(run)), "external root")
    slot = run / r["directory"]
    baseline = run / r["ownerDirectory"] / "baseline"
    origin = slot / "clean" if r["arm"] == "clean" else baseline
    return slot / "arm", origin, baseline


def bind(run, src, slot):
    """Use only the approved inventory's slot and source map. No self-referential plan pins."""
    r = request(*(slot[k] for k in ("row", "case", "trial", "output", "arm")))
    need(slot["lane"] == "serial" and slot["condition"] is None
         and r["key"] == "slot/" + slot["slot"], "slot mismatch")
    paths(run, r)
    files = [SELF, "verification/deterministic/b1_edit.py", "verification/deterministic/b1_edit_lake.py",
             "lean-toolchain", *("verification/deterministic/warm/" + m + ".py"
             for m in ["bound", "whole", "check_whole", "buildlog", "ranked", "trial", "sources", "jobcost"])]
    for name in files:
        same(digest(ROOT / name), src["files"][name]["sha256"], "adapter source " + name)
    spec = dict(policy=key(slot), lane="serial", revision=src["commit"])
    return dict(keys=[r["key"]], lane="serial", revision=src["commit"], condition=None, policy=key([spec]),
                output=r["directory"], env=environment(), argv=[sys.executable, "-IB", SELF, "run", str(run),
                r["row"], r["case"], str(r["trial"]), r["output"], r["arm"]])


def artifacts(mod):
    return {mod + ".lean", *(str(LIB / (mod + ext)) for ext in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")),
            *(str(IR / (mod + ext)) for ext in (".c", ".c.hash", ".setup.json"))}


def seed(origin, clean):
    """Check the physical seed. The supervisor separately verifies production and closure."""
    root = origin / "original"
    pins = load(origin / "prepare/support.json")
    files = tree(root)
    allowed = bound.ranked.COMMON - {"EditInputs"} | EXTRAS
    required = {"GetterData", "ReceiptProfiles", "Observers"} | EXTRAS
    need(all(m + ".olean" in pins for m in required), "support omission")
    for name, pin in pins.items():
        rel = Path(name)
        need(set(pin) == {"path", "sha256"} and rel.as_posix() == name and not rel.is_absolute()
             and ".." not in rel.parts and name.endswith((".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"))
             and (name.split(".")[0] in allowed if len(rel.parts) == 1 else
                  rel.parts[0] in {"Theseus", "Qq", "Batteries", "Iris"}), "support scope")
        same(files[str(LIB / rel)], pin["sha256"], "support digest " + name)
    fixed = {"lean-toolchain", "lakefile.toml", "EditInputs.lean", *(str(LIB / f) for f in pins)}
    t.check_support(root, pins, [] if clean else ["EditInputs", *t.NAMES])
    if not clean:
        fixed.update(artifacts("EditInputs"))
        for case in CASES.values():
            mod = "Measured" + case
            fixed.update(artifacts(mod))
            need((root / (mod + ".lean")).read_bytes() == bound.ranked.parent(case, "original").encode(),
                 "original parent")
        if "lake-manifest.json" in files:
            fixed.add("lake-manifest.json")
            same(bound.reader.read(root / "lake-manifest.json")["packages"], [], "external package")
    need(files.keys() == fixed, "unexpected seed inventory")
    return files, pins


def edit(r, baseline):
    case, = [c for c in bound.CASES if c.name == CASES[r["case"]]]
    mode = r["mode"]
    paths = bound.w.proposals(baseline, case, mode)
    header = "".join(f"-- {f.name} SHA256 {digest(f)}\n" for f in sorted(paths))
    source = (header + bound.w.wrap(bound.parent(case, mode))).encode()
    payload = {p.name: p.read_bytes() for p in paths}
    local = case.name.lower() + ".dag.json"
    if local in payload:
        payload[str(LIB / local)] = payload[local]
    return case, source, payload


def stages(r, package):
    """Return the complete, ordered set of child commands."""
    name = r["module"]
    builds = (["EditInputs"] if r["arm"] == "clean" else []) + [name]
    return [(m, ["lake", "-v", "build", "+" + m + ":olean"], {}) for m in builds] + [
        ("replay", ["leanchecker", "-v", name], {"LEAN_PATH": str(package / LIB)})]


def outcome(stage, name, stdout, stderr):
    if stage == "replay":
        need(stdout.splitlines() == ["replaying " + name] and not stderr, "named replay")
    else:
        need(sum(f" Built {stage} (" in line for line in stdout.splitlines()) == 1
             and f"Replayed {stage}" not in stdout, "missing new module " + stage)
        if stage != "EditInputs":
            need(not stderr, "module diagnostics")
        # cold_job checks the entire dependency transcript. Its absolute
        # compiler path can legitimately contain a measured module name.


def run(root, r):
    folder, origin, baseline = paths(root, r)
    need(folder.parent.resolve(strict=True) == folder.parent, "slot directory")
    folder.mkdir()
    pkg, logs = folder / "package", folder / "logs"
    clocks = dict(startNs=monotonic_ns())
    before, _ = seed(origin, r["arm"] == "clean")
    clocks["copyStartNs"] = monotonic_ns()
    shutil.copytree(origin / "original", pkg, symlinks=True)
    same(tree(pkg), before, "clone mismatch")
    clocks["copyEndNs"] = monotonic_ns()
    for stage, args, extra in stages(r, pkg):
        if stage == r["module"]:
            t.write(logs / "before.json", t.encode(tree(pkg)))
            clocks["editStartNs"] = monotonic_ns()
            _, content, payload = edit(r, baseline)
            for name, data in payload.items():
                t.write(pkg / name, data)
            file = pkg / (stage + ".lean")
            with file.open("xb" if r["arm"] == "clean" else "wb") as f:
                f.write(content)
            clocks["editEndNs"] = monotonic_ns()
        outcome(stage, r["module"], *t.job(logs, stage, pkg, args, **extra))
        if stage == r["module"]:
            t.write(logs / "after.json", t.encode(tree(pkg)))
    clocks["endNs"] = monotonic_ns()
    t.write(folder / "clock.json", t.encode(clocks))
    data = check(root, r, producing=True)
    t.write(folder / "report.json", t.encode(data))
    return data


def jobs(logs, package, r, clocks):
    stages_ = stages(r, package)
    expected = {"before.json", "after.json", *(name + "." + ext for name, _, _ in stages_
                for ext in ("cmd", "status", "stdout", "stderr"))}
    actual = tree(logs)
    need(actual.keys() == expected, "stage inventory")
    records = {}
    for name, args, extra in stages_:
        raw = load(logs / (name + ".status"))
        cmd, status = t.jobcost.successful(load(logs / (name + ".cmd")), raw, measured=True)
        same(cmd, dict(cwd=str(package), args=args, env=environment() | extra, timeout=240), "stage " + name)
        same(status, dict(cmd, code=0, elapsedNs=raw["elapsedNs"], stdout=actual[name + ".stdout"],
                          stderr=actual[name + ".stderr"]), "status " + name)
        out = (logs / (name + ".stdout")).read_text()
        err = (logs / (name + ".stderr")).read_text()
        outcome(name, r["module"], out, err)
        records[name] = raw
    t.jobcost.serial(records.values())
    chain = ["startNs", "copyStartNs", "copyEndNs", "editStartNs", "editEndNs", "endNs"]
    need(clocks.keys() == set(chain) and all(type(v) is int and v > 0 for v in clocks.values())
         and all(clocks[a] <= clocks[b] for a, b in zip(chain, chain[1:])), "clock order")
    if "EditInputs" in records:
        dep = records["EditInputs"]["usage"]
        need(clocks["copyEndNs"] <= dep["startNs"] < dep["endNs"] <= clocks["editStartNs"], "setup time")
    need(clocks["editEndNs"] <= records[r["module"]]["usage"]["startNs"]
         and records["replay"]["usage"]["endNs"] <= clocks["endNs"], "build clock")
    return [dict(stage=k, receipt=actual[k + ".status"], usage=v["usage"]) for k, v in records.items()]


def check(root, r, *, producing=False):
    folder, origin, baseline = paths(root, r)
    pkg, logs = folder / "package", folder / "logs"
    need(folder.resolve(strict=True) == folder and {p.name for p in folder.iterdir()} ==
         {"clock.json", "package", "logs"} | (set() if producing else {"report.json"}), "arm inventory")
    clocks = load(folder / "clock.json")
    records = jobs(logs, pkg, r, clocks)
    clean = r["arm"] == "clean"
    original, pins = seed(origin, clean)
    before, after = (load(logs / (stage + ".json")) for stage in ("before", "after"))
    if clean:
        need(all(before[p] == h for p, h in original.items()), "changed clean support")
        expected = original.keys() | artifacts("EditInputs")
        if "lake-manifest.json" in before:
            expected.add("lake-manifest.json")
            same(bound.reader.read(pkg / "lake-manifest.json")["packages"], [], "external package")
        need(before.keys() == expected, "unexpected clean dependency")
    else:
        same(before, original, "warm clone")
    same(after, tree(pkg), "final package")
    mod = r["module"]
    t.check_support(pkg, pins, ["EditInputs", mod] if clean else ["EditInputs", *t.NAMES])
    case, source, payload = edit(r, baseline)
    changed = artifacts(mod)
    need(after.keys() == before.keys() | changed | payload.keys(), "edited files")
    need(all(after[p] == h for p, h in before.items() if p not in changed), "mutated dependency")
    need(after[mod + ".lean"] == sha256(source).hexdigest()
         and all(after[p] == sha256(d).hexdigest() for p, d in payload.items()), "changed source or payload")
    observation = lake.read(r, root, pkg, logs, baseline, modules=_warm)
    need(observation["status"] == records[-2]["receipt"], "crossed measurement")
    support = key({name: p["sha256"] for name, p in pins.items()})
    result = dict(schema=SCHEMA, request=r, clock=clocks, stages=records, support=support,
                  module=mod, roots=case.roots(), replay=[mod], payloads=sorted(payload),
                  measurement=observation, acceptance=False, scope="single-module-build-and-replay")
    if not producing:
        same(load(folder / "report.json"), result, "different observation")
    return result


def checked_observation(root, src, slot, owner, expected_report):
    """Only call with a separately verified B1 slot, route and supervisor file pin."""
    r = request(*(slot[k] for k in ("row", "case", "trial", "output", "arm")))
    same({k: owner[k] for k in r}, r, "slot owner")
    same(owner["command"], key(bind(root, src, slot)), "reviewed arm command")
    report = paths(root, r)[0] / "report.json"
    same(digest(report), expected_report, "supervisor pin")
    data = check(root, r)
    same(digest(report), expected_report, "supervisor pin during check")
    return dict(data["measurement"], role=key(owner), clock=data["clock"], support=data["support"],
                stages=data["stages"], report=expected_report)


def main():
    need(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd() == ROOT and
         Path(__file__).absolute() == ROOT / SELF, "use python3 -IB at project root")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("mode", choices=["run", "check"])
    parser.add_argument("root", type=Path)
    parser.add_argument("row", choices=list(ARMS))
    parser.add_argument("case", choices=list(CASES))
    parser.add_argument("trial", type=int, choices=TRIALS)
    parser.add_argument("output", choices=PASSES)
    parser.add_argument("arm", choices=list(MODE))
    opts = parser.parse_args()
    r = request(opts.row, opts.case, opts.trial, opts.output, opts.arm)
    need(all(os.environ.get(k) == v for k, v in environment().items()), "job environment")
    data = (run if opts.mode == "run" else check)(opts.root, r)
    sys.stdout.buffer.write(t.encode(data))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, TypeError, KeyError, IndexError, RecursionError) as exc:
        sys.exit(f"edit arm rejected: {exc}")
