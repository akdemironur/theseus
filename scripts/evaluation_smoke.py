"""Development-only smoke test using the existing reference stress fixture."""
import argparse
import json
from pathlib import Path
import shutil

from framework_measure import check, digest, read, write
from framework_stress import sources
import framework_evaluate as E


def sample(folder):
    data, _, answer = sources("updates", 1)
    inputs, plan = folder / "source", folder / "proofs"
    (inputs / "Sample").mkdir(parents=True)
    (plan / "Sample").mkdir(parents=True)
    for file in ("adjust.hpp", "case.cpp", "Wrong.lean"):
        (inputs / "Sample" / file).write_text(data[file])
    write(inputs / "Sample" / "oracle.json", {"start": 0, "after": 1, "allowed": [1]})
    (inputs / "Sample" / "Spec.md").write_text("Increment within range and return the new value.\n")
    contract = 'cpp_ref p "adjust" [x ↦ x + 1] returns (x + 1)'
    domain = "∀ x : Int, Fits x → Fits (x + 1) → "
    spec = domain + contract.replace("ref p ", "ref program ")
    body = "∀ {p : Program}, Header.Linked library p → " + domain + contract
    client = f"({spec}) → VerifiedMain program (· = 1) (fun _ => False)"
    case = dict(id="Sample", source="framework_stress.reference, development", family="reference",
                shape="updates1", spec="Spec.md", oracle="oracle.json", namespace="Stress", answer=answer,
                header=["Library", "library", "adjust.hpp"], program=["Program", "program", "case.cpp"],
                groups={
                    "Proof": dict(role="body", name="provider", type=body,
                                  requires=["Theseus.Framework.Definition.refSpec",
                                            "Theseus.Logic.Source.Updates.inc"]),
                    "Caller": dict(role="client", name="caller", type=client,
                                   requires=["Theseus.Logic.RefSpec"]),
                    "Link": dict(role="link", name="linked", requires=["Stress.header"]),
                    "Safety": dict(role="safety", name="safe"),
                    "Witness": dict(role="witness", name="witness"),
                    "Wrong": dict(role="control", expect=["case «case.cpp:", "Int.ofNat 2"])})
    write(inputs / "cases.json", dict(round="development", cases=[case]))
    write(plan / "plan.json", {"Sample": {"Proof": "specifications", "Caller": "contract",
                                         "Link": "interactive", "Safety": "interactive",
                                         "Witness": "interactive"}})
    data["Proof.lean"] = data["Proof.lean"].replace("(fit :", "(_fit :")
    data["Link.lean"], safety = data["Link.lean"].split("theorem safe")
    data["Link.lean"] += "end Stress\n"
    data["Safety.lean"] = "import Link\nnamespace Stress\nopen Theseus.Logic\ntheorem safe" + safety
    for mod in read(plan / "plan.json")["Sample"]:
        file = mod + ".lean"
        (plan / "Sample" / file).write_text(data[file])


def rejects(fn, label):
    try:
        fn()
    except ValueError as exc:
        print("rejected", label, exc, flush=True)
    else:
        raise AssertionError(f"accepted {label}")


def check_controls(root, source, first):
    """Check malformed manifests and actual diagnostics with an extra Lean error."""
    for label, value in (("scalar", "2"), ("blank", ["2", " \t"]), ("empty", []), ("duplicate", None)):
        altered = root / label
        shutil.copytree(source, altered)
        manifest = altered / "cases.json"
        data = read(manifest)
        groups = data["cases"][0]["groups"]
        if label == "duplicate":
            groups["Again"] = dict(groups["Caller"], name="again")
        else:
            groups["Wrong"]["expect"] = value
        manifest.write_text(json.dumps(data))
        rejects(lambda: E.manifest(altered), label)

    case = read(source / "cases.json")["cases"][0]
    control = case["groups"]["Wrong"]
    job, = E.commands("Wrong", control)
    original = first / "Sample/Wrong"
    row, = read(original / "stages.json")
    for label, error in (("double", "error:"), ("typed", "error(lean.unknownIdentifier):")):
        folder = root / label
        shutil.copytree(original, folder)
        log = folder / "proof.log"
        log.write_text(f"Wrong.lean:1:1: {error} unknown identifier\n" + log.read_text())
        status = E.stage_result(dict(row, log=digest(log)), job, folder, control, case)
        check(status == "unexpected control outcome", f"accepted extra {label} diagnostic")


def exercise(root):
    """Exercise the frozen pipeline, synthetic negatives and changes to saved observations."""
    source, proofs = root / "source", root / "proofs"
    frozen, attempt, first = root / "frozen", root / "attempt", root / "first"
    E.freeze(source, frozen)
    E.prepare(frozen, proofs, attempt)
    run = E.run(attempt, first, True)
    check(run == E.run(attempt, first, False), "first check")
    check(run["automatic_bodies"] == run["automatic_clients"] == run["complete"] == 1, "first pass")
    print("first pass", run["outcomes"], flush=True)
    check_controls(root, source, first)

    # Never edit the original evidence. Corrupt isolated copies.
    for label, file, token, replacement in (
        ("denominator", "summary.json", b'"planned": 1', b'"planned": 0'),
        ("credit", "summary.json", b'"automatic": true', b'"automatic": false'),
        ("number", "summary.json", b'"automatic": true', b'"automatic": 1'),
        ("status", "Sample/Caller/stages.json", b'"returncode": 0', b'"returncode": false'),
        ("stopped", "Sample/Caller/stages.json", b'"timeout": false', b'"timeout": 0'),
        ("control", "Sample/Wrong/proof.log", b"Int.ofNat 2", b"Int.ofNat 1"),
        ("link", "Sample/Link/Link.olean", b"", b"extra"),
        ("audit", "Sample/Caller/Inspect.lean", b"clientBoundary", b"forged"),
        ("replay", "Sample/Proof/stages.json", b'"kernel"', b'"absent"'),
        ("input", "archive/sources/Sample/case.cpp", b"int ", b"long "),
    ):
        victim = root / label
        shutil.copytree(first, victim)
        path = victim / file
        data = path.read_bytes()
        check(token in data, f"no mutation {file}")
        path.write_bytes(data.replace(token, replacement, 1))
        rejects(lambda: E.run(attempt, victim, False), label)

    bad = root / "bad"
    shutil.copytree(proofs, bad)
    p = bad / "Sample" / "Proof.lean"
    p.write_text(p.read_text().replace("x + 1) := by", "x + 2) := by"))
    w = bad / "Sample" / "Witness.lean"
    w.write_text("import Program\nnamespace Stress\ntheorem witness : True := True.intro\nend Stress\n")
    changed = root / "changed"
    E.prepare(frozen, bad, changed, first)
    rejects(lambda: E.run(changed, root / "mismatch", True, first), "different proof on recheck")
    negative = root / "negative"
    broken = E.run(changed, negative, True)
    check(broken == E.run(changed, negative, False), "retained negative report")
    outcomes = {s["module"]: s["status"] for s in broken["records"]}
    check(outcomes["Proof"] == "unresolved obligation" and outcomes["Witness"] == "failed audit" and
          outcomes["Caller"] == "pass" and outcomes["Link"] == outcomes["Safety"] == "blocked" and
          broken["complete"] == broken["automatic_clients"] == 0, f"negative controls {outcomes}")
    print("negative round", broken["outcomes"], flush=True)
    hidden = root / "hidden"
    shutil.copytree(proofs, hidden)
    caller = hidden / "Sample" / "Caller.lean"
    caller.write_text("import Bridge\n" + caller.read_text())
    (hidden / "Sample" / "Bridge.lean").write_text(
        "import Proof\nnamespace Stress\n"
        "theorem helper : type_of% (@provider) := @provider\nend Stress\n")
    plan = read(hidden / "plan.json")
    plan["Sample"].update(Bridge="interactive", Caller="interactive")
    (hidden / "plan.json").write_text(json.dumps(plan))
    conceal = root / "conceal"
    E.prepare(frozen, hidden, conceal, negative)
    rejected = root / "rejected"
    leaks = E.run(conceal, rejected, True)
    check(leaks == E.run(conceal, rejected, False), "retained import control")
    outcome = {s["module"]: s["status"] for s in leaks["records"]}
    log = (rejected / "Sample/Caller/audit.log").read_text()
    check(outcome["Bridge"] == "pass" and outcome["Caller"] == "failed audit" and
          "import implementation or witness module Proof" in log, f"indirect import {outcome}")
    print("rejected indirect provider", leaks["outcomes"], flush=True)

    fixed = root / "fixed"
    E.prepare(frozen, proofs, fixed, rejected)
    for lock, label, origin in [(fixed, "assisted", None), (attempt, "recheck", first)]:
        dest = root / label
        checked = E.run(lock, dest, True, origin)
        check(checked == E.run(lock, dest, False, origin), label)
        check(checked["complete"] == 1 and checked["mode"] == label and
              checked["automatic_bodies"] == checked["automatic_clients"] == 0, "credit after first pass")
        print(label, checked["outcomes"], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    root = args.directory.resolve()
    sample(root)
    if args.test:
        exercise(root)
