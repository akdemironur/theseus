"""Two original and two edited local plan proofs with external ranking certificates."""
import argparse
import json
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import trial
from trial import src, CASES, LIB, NAMES, ROOT, job, write, require, digest, encode
import check_observer as observer

SRC = ROOT / "tests/framework/ranked"
COMMON = set("""A AB Accumulator AccumulatorPublic B BA CommandCost Compare Count EditA EditB
    EditInputs GetterData Measured MeasuredRecall Observers OwnerDestroy Qq ReceiptProfiles
    Replace Reset ReuseCount ReuseReset Shift""".split())
FLAGS = ["lean", "-j1", "-DElab.async=false"]
CERTS = ["Rank" + c for c in CASES]


def parent(case, arm):
    require(case in CASES and arm in ("original", "declaration", "subproof"), "ranking case")
    if arm == "original":
        code = src.version(case, arm)
    else:
        code = "import EditInputs\n" + src.observer.source(case, arm)
    code = src.snapshots.once(code, "import Reuse" + case, "import Rank" + case)
    if arm != "subproof":
        code = src.snapshots.once(code, "refine ⟨fixed _ _,rfl,rfl,rfl,rfl,",
                                  "refine ⟨fixed _ _,rfl,rfl,rfl,oldRanking a,")
    return code


def compile_unit(logs, root, mod, path):
    out, err = job(logs, mod, root, FLAGS + ["-R", root, "-o", root / (mod + ".olean"),
                  root / (mod + ".lean")], LEAN_PATH=path)
    require(not err and not any(s in out for s in ("sorryAx", "warning:", "error:")), "bad proof " + mod)
    return out


def support(base, work):
    # Share only dependencies, no previous parent, receipt or consumer.
    shared = work / "support"
    shared.mkdir()
    require({p.stem for p in base.glob("*.olean")} == COMMON | set(NAMES), "unexpected prepared inputs")
    pins = {}
    for path in sorted(base.rglob("*")):
        if not path.is_file():
            continue
        name = path.relative_to(base)
        if len(name.parts) == 1 and name.name.split(".")[0] not in COMMON:
            continue
        require(name.parts[0] in ("Batteries", "Iris", "Qq", "Theseus") or len(name.parts) == 1,
                "extra namespace")
        if not path.name.endswith((".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")):
            continue
        pins[str(name)] = digest(path)
        dest = shared / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.symlink_to(path)
    write(work / "support.json", encode(dict(base=str(base), files=pins)))
    for case in CASES:
        mod = "Rank" + case
        write(shared / (mod + ".lean"), (SRC / (mod + ".lean")).read_bytes())
        report = compile_unit(work / "certs", shared, mod, str(shared))
        require(report.startswith("'" + CASES[case][4] + ".oldRanking' "), "missing prior equality")
    trial.replay(work / "certs", shared, str(shared), CERTS)


def prior(work):
    orig = work / "original"
    root = orig / LIB
    root.mkdir(parents=True)
    for path in (work / "support").iterdir():
        if path.suffix != ".lean":
            (root / path.name).symlink_to(path, target_is_directory=path.is_dir())
    for case in CASES:
        mod = "Measured" + case
        write(root / (mod + ".lean"), parent(case, "original"))
        compile_unit(work / "before", root, mod, str(root))
    trial.replay(work / "before", root, str(root), NAMES)
    trial.export_nodes(work, orig)
    trial.export_getters(work, orig)
    for case in CASES:
        output = json.loads((work / "export" / (case + ".stdout")).read_bytes())
        require(CASES[case][4] + ".oldRanking" in output["direct"], "missing ranked child")


def install(work, arm):
    target = work / arm
    target.mkdir()
    logs = work / (arm + "-logs")
    result = {}
    for case in CASES:
        key, side = case.lower(), CASES[case][0]
        inputs = [work / "getters" / ("getter" + side + ".dag.json")]
        if arm == "subproof":
            inputs += [work / "nodes" / (key + ext) for ext in (".json", ".dag.json")]
        for p in inputs:
            write(target / p.name, p.read_bytes())
        pins = "".join(f"-- {p.name} SHA256 {digest(p)}\n" for p in sorted(inputs))
        mod = "Measured" + case
        write(target / (mod + ".lean"), pins + parent(case, arm))
        text = compile_unit(logs, target, mod, str(work / "support"))
        profile = next(c for c in observer.c.CASES if c.name == case)
        result[case] = observer.commands(text, profile, arm)
    write(work / (arm + ".json"), encode(result))

def compare(work):
    for case, (side, _, _, _, ns, _, _) in CASES.items():
        name = "Measured" + case
        goals = [ns + ".exchanged", "Observers.retained" + side]
        paths = [work / arm / (name + ".olean") for arm in ("declaration", "subproof")]
        out, err = job(work / "comparisons", name, ROOT, ["lean", "-j1", "--run",
                       src.HERE.parent / "stress/Judgments.lean", *paths, *goals])
        require(not err and out.splitlines() == goals, "changed goal")


def audit_support(work, helpers, client):
    out = work / "libraries"
    for mod in ("KernelDeps", "AuditModules", "AuditParts"):
        part = Path("tests/framework") / (mod + ".olean")
        write(out / part, (helpers / part).read_bytes())
    write(out / "MaintenanceClient.olean", (client / "MaintenanceClient.olean").read_bytes())


def audit(work, arm):
    target = work / arm
    out = work / (arm + "-checks")
    logs = work / (arm + "-audit")
    out.mkdir()
    path = os.pathsep.join(str(p) for p in (out, target, work / "support", work / "libraries"))
    modules = list(NAMES)
    inputs = trial.audit_inputs(target, "subproof")
    if arm == "declaration":
        del inputs["Retained"]
    for mod, data in inputs.items():
        if mod.endswith(".json"):
            write(out / mod, data)
            continue
        write(out / (mod + ".lean"), data)
        log = compile_unit(logs, out, mod, path)
        if mod == "Retained":
            rows = [json.loads(line) for line in log.splitlines()]
            require([r["module"] for r in rows] == list(NAMES) and
                    all(r["sourceArgument"] == 8 and
                        r["rejected"] == ["beta substitute", "unused binding"] for r in rows),
                    "retained proof check")
        elif mod == "GetterAudit":
            require(log.splitlines() == [f"'Maintenance.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    for n in ("linksA", "linksB", "rejectA", "rejectB")], "missing getter check")
        else:
            require(not log, "unexpected audit diagnostic")
        modules.append(mod)
    trial.replay(logs, out, path, modules)


def control(work, mod):
    out = work / mod
    out.mkdir()
    roots = [out, work / "support", work / "libraries"]
    if mod == "RankAudit":
        roots.insert(1, work / "subproof")
    path = os.pathsep.join(map(str, roots))
    write(out / (mod + ".lean"), (SRC / (mod + ".lean")).read_bytes())
    log = compile_unit(out, out, mod, path)
    if mod == "RankAudit":
        expected = [f"{ns}.oldRanking at Checked.mk[9], consumed at exchange[8], "
                    "rejected reflexive and unused-certificate controls"
                    for ns in ("Count.Replay", "OwnerReset.Replay")]
    else:
        expected = [f"'{ns}.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    for ns, neg in (("Count.Replay", "newPriority"), ("OwnerReset.Replay", "lostLifetime"))
                    for n in ("fromTrace", "stableChoice", neg)]
    require(log.splitlines() == expected, "different control response")
    trial.replay(out, out, path, [mod])


def run(base, helpers, client, work):
    require(work.is_absolute() and work == work.resolve() and not work.is_relative_to(ROOT),
            "use a new external directory")
    work.mkdir()
    support(base.resolve(strict=True), work)
    prior(work)
    for arm in ("declaration", "subproof"):
        install(work, arm)
    compare(work)
    audit_support(work, helpers, client)
    for arm in ("declaration", "subproof"):
        audit(work, arm)
    for mod in ("RankControls", "RankAudit"):
        control(work, mod)
    for name, pin in json.loads((work / "support.json").read_bytes())["files"].items():
        require(digest(work / "support" / name) == pin, "changed support object")
    print("Count and Reset ranked proofs, declarations, controls and comparisons checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("base", "helpers", "client", "work"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    run(args.base, args.helpers, args.client, args.work)
