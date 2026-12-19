"""Recompute the public framework snapshot in a built source tree."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path

from framework_measure import HEARTBEATS, ROOT, SECONDS, check, digest, read
from framework_surface import query, report


def fingerprint(values):
    return sha256(json.dumps(values, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def group(paths):
    hashes = {}
    for path in sorted(paths):
        check(path.is_file() and not path.is_symlink(), f"missing regular file {path}")
        hashes[str(path)] = digest(path)
    check(hashes, "empty snapshot group")
    return {"files": len(hashes), "sha256": fingerprint(hashes)}


def snapshot():
    """Paths are relative to the source root, independent of the checkout and build location."""
    core = set(Path("Theseus").rglob("*.lean"))
    framework = {p for p in core if p.parts[1] in {"Framework", "Framework.lean"}}
    applications = {p for p in core if p.parts[1] == "Applications"}
    runtime = core - framework - applications
    runtime.update(map(Path, ("Main.lean", "Theseus.lean", "lakefile.toml", "lake-manifest.json",
                              "lean-toolchain")))
    verifier = ["scripts/theseus-verify", "scripts/VerifyAudit.lean.in",
                "scripts/VerifyLink.lean.in", "scripts/VerifyReport.lean"]
    protocol = ["verification/draws.tsv", "verification/inventory.json", "verification/cost-policy.json",
                "verification/measurement-framework.json", "verification/Ranges.lean",
                "verification/Surface.lean", "scripts/framework_measure.py", "scripts/framework_stress.py",
                "scripts/framework_surface.py", "scripts/framework_snapshot.py", "scripts/axiom_report.py",
                "fuzz/framework_campaign.py", "docs/FrameworkProtocol.md",
                "scripts/framework_evaluate.py", "docs/FrameworkEvaluation.md"]
    plan = read(Path("verification/measurement-framework.json"))
    policy = read(Path("verification/cost-policy.json"))
    surface = report(plan, policy, *query())
    return {
        "framework": group(framework), "other_lean_and_pins": group(runtime),
        "development_applications": group(applications), "verifier": group(map(Path, verifier)),
        "protocol": group(map(Path, protocol)),
        "comparison_limits": {"lean_threads": 1, "heartbeats": HEARTBEATS, "seconds": SECONDS},
        "application_registrations_and_labels": surface["registry"],
        "procedural_registrations": surface["registration_sites"],
        "public_invocations": surface["calls"], "direct_declarations": surface["records"],
    }


def validate(saved, actual):
    for key in sorted(saved.keys() | actual.keys()):
        check(key in saved and key in actual and fingerprint(saved[key]) == fingerprint(actual[key]),
              f"framework snapshot differs in {key}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path, help="require an exact match to a saved snapshot")
    path = parser.parse_args().check
    expected = read(path) if path else None
    os.chdir(ROOT)
    result = snapshot()
    if path:
        validate(expected, result)
        print("Matched the source, proof registry, public verifier and comparison protocol")
    else:
        print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
