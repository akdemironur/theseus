"""Separate frozen and current predicates. Inputs are independently authorized full maps."""
import json
import re

import b1_coverage as c
import b1_current_build as build
from b1_coverage import key, need
from b1_current_build import same

SELF = c.BASE + "b1_history_snapshot.py"
V3 = "verification/framework-v3.json"
V3_PIN = "514a3bfb442ff934dcedd732be72acefac11174e7c95dea5a766891b25bf851a"
MATCH = "Matched the source, proof registry, public verifier and comparison protocol"
LIMITS = dict(lean_threads=1, heartbeats=25_000_000, seconds=240)
CORE = "Main.lean Theseus.lean lakefile.toml lake-manifest.json lean-toolchain".split()
VERIFIER = "scripts/theseus-verify scripts/VerifyAudit.lean.in scripts/VerifyLink.lean.in scripts/VerifyReport.lean".split()
PROTOCOL = ("verification/draws.tsv verification/inventory.json verification/cost-policy.json "
            "verification/measurement-framework.json verification/Ranges.lean verification/Surface.lean "
            "scripts/framework_measure.py scripts/framework_stress.py scripts/framework_surface.py "
            "scripts/framework_snapshot.py scripts/axiom_report.py fuzz/framework_campaign.py "
            "docs/FrameworkProtocol.md scripts/framework_evaluate.py docs/FrameworkEvaluation.md").split()
OBSERVED = ["application_registrations_and_labels", "procedural_registrations", "public_invocations", "direct_declarations"]


def buckets(files):
    """Group source identities as framework_snapshot.snapshot and b1_registry.inputs do."""
    lean = {f for f in files if f.startswith("Theseus/") and f.endswith(".lean")}
    engine = {f for f in lean if f == "Theseus/Framework.lean" or f.startswith("Theseus/Framework/")}
    apps = {f for f in lean if f.startswith("Theseus/Applications/")}
    paths = dict(framework=engine, development_applications=apps, other_lean_and_pins=(lean-engine-apps) | set(CORE),
                 verifier=VERIFIER, protocol=PROTOCOL)
    groups = {}
    for group, names in paths.items():
        need(names and set(names) <= files.keys(), "missing " + group)
        groups[group] = {p: files[p] for p in sorted(names)}
        need(all(re.fullmatch(r"[a-f0-9]{64}", h) for h in groups[group].values()), "bad member digest")
    return groups


def fingerprints(groups):
    return {g: dict(files=len(v), sha256=key(v)) for g, v in groups.items()}


def parse(raw, pin, groups):
    same(c.digest(raw), pin, "snapshot pin")
    def unique(items):
        record = dict(items)
        need(len(record) == len(items), "duplicate key")
        return record
    report = json.loads(raw.decode(), object_pairs_hook=unique)
    c.encode(report)
    same(sorted(report), sorted([*groups, "comparison_limits", *OBSERVED]), "snapshot shape")
    same({k: report[k] for k in groups}, fingerprints(groups), "source group")
    same(report["comparison_limits"], LIMITS, "limits")
    need(all(type(report[n]) is int and report[n] > 0 for n in OBSERVED[2:]), "counts")
    need(all(type(report[n]) is dict and report[n] for n in OBSERVED[:2]), "registry maps")
    return report


def difference(old, now):
    delta = {}
    for name, left in old.items():
        right = now[name]
        keys = left.keys() | right.keys()
        kinds = {"absent": [], "added": [], "changed": [], "unchanged": []}
        for path in sorted(keys):
            category = ("absent" if path not in right else "added" if path not in left else
                        "changed" if left[path] != right[path] else "unchanged")
            kinds[category].append(path)
        delta[name] = kinds
    return delta


def compare(historical, original, src, live, current, registry, lo):
    """Raw JSON and plain relative path -> SHA256 maps. No filesystem or historical imports.

    current and registry are *authenticated* current-build and registry receipts. An exact
    comparison of the archived report still requires the original compiled v3 check.
    """
    policy, _, panel = c.policies()
    same(key(historical), panel["all_sources"], "approved B0 view")
    files = {k: v["sha256"] for k, v in src["files"].items()}
    same([historical[V3], files[V3]], [V3_PIN, V3_PIN], "original v3 retained")
    same([current["revision"], current["tree"], current["schema"], current["status"], current["acceptance"]],
         [src["commit"], src["tree"], build.SCHEMA, "checked-observations", False], "current build")
    build.barrier(current, registry)
    same([registry["schema"], registry["exit"]], ["theseus.b1-registry/1", 0], "registry receipt")
    need(type(lo) is type(registry["end"]) is int and registry["start"] < registry["end"] <= lo, "registry barrier")
    need(policy["launch"] != src["commit"], "distinct revisions")
    frozen, actual = buckets(historical), buckets(files)
    saved = parse(original, V3_PIN, frozen)
    reviewed = parse(live, registry["expectedSha256"], actual)
    changes = difference(frozen, actual)
    return dict(frozen=dict(revision=policy["launch"], tree=policy["tree"], sources=key(historical),
                            groups=fingerprints(frozen), snapshot=V3_PIN),
                current=dict(revision=src["commit"], tree=src["tree"], groups=fingerprints(actual),
                             build=current["observation"], plan=current["planSha256"],
                             registry=build.canonical_digest(registry), expected=registry["expectedSha256"]),
                completeOldSourceSubset=all(not x["changed"] and not x["absent"] for x in changes.values()),
                sameFullReport=c.encode(saved) == c.encode(reviewed),
                changedReportFields=[x for x in OBSERVED if c.encode(saved[x]) != c.encode(reviewed[x])],
                changes=changes)
