"""Static phase 4 loop-cleanup comparison. Run python3 -I -B on this file.

Matched costs include statements, definitions, links and witness applications.
The old GrowthProvider supplies the checked wrapper bodies to InteractionClient.
Charge its entire source once in common, even though only parts are opened.
Keep the supplementary loop price judgment, audit commands and negative tests
outside the four operational cuts. Counts cannot establish proof dependencies.
"""
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
PLAN = "verification/deterministic/matrix/plan.json"
METER = "scripts/framework_measure.py"
G, P = "tests/framework/lifetime", "tests/framework/partial"
M, R = "Theseus/Library/Mini", "Theseus/Applications/Growth"
ARMS = dict(zip("DLCB", ("direct", "inferred-loop", "composed-cleanup", "both"), strict=True))


def apps(*ends):
    return list(zip(ends, ARMS, strict=True))


# Inclusive ends in source order. D/L/C/B are individual assembly proofs.
# The two loop and two cleanup proofs are reused across different assemblies.
GROWTH = {
    "InteractionLoop": [(30, "common"), (34, "explicit"), (136, "inferred"),
                        (144, "audit"), (145, "common")],
    "InteractionCleanup": [(32, "common"), (49, "manual"), (55, "composed"),
                           (112, "common"), (115, "audit"), (116, "common")],
    "InteractionCleanupFill": [(141, "common"), (144, "audit"), (145, "common")],
    "InteractionCleanupRun": [(38, "common"), *apps(41, 44, 47, 50), (60, "common"),
                              *apps(62, 64, 66, 69), (101, "controls"), (112, "audit"), (113, "common")],
    "InteractionClient": [(66, "common"), (73, "audit"), (74, "common")],
    "GrowthProvider": [(138, "template")],
    "InteractionLink": [(9, "common"), *apps(12, 15, 18, 21), *apps(23, 25, 27, 30),
                        (38, "audit"), (39, "common")],
    "InteractionAudit": [(10, "common"), *apps(13, 16, 19, 22), (82, "audit"), (83, "common")],
    "InteractionLoopCharges": [(170, "debit")],
    "InteractionLoopAudit": [(79, "debit")],
}
PARTIAL = {
    "Interaction": [(18, "common"), (22, "explicit"), (27, "inferred"), (71, "common"),
                    *apps(72, 73, 74, 76), (94, "common"), *apps(103, 112, 121, 130),
                    (147, "audit"), (148, "common")],
    "InteractionCleanup": [(38, "common"), (100, "manual"), (242, "composed"),
                           (248, "audit"), (249, "common")],
    "InteractionAudit": [(70, "controls"), (130, "audit")],
}

# Selected whole-file imports for context. These are not exclusive arm
# dependencies. For example, publication still uses Mini.destroy on success.
WHOLE = {
    "growth.explicit-loop": (R, "Loop Allocate"),
    "growth.scan": (R, "Source Parameters Invariant Iteration Setup"),
    "growth.settlement": (R, "Append Unwind Rollback Publication Commit Settlement"),
    "growth.manual-cleanup": (M, "Destruction DestroyRules Discard"),
    "growth.clear": (M, "ClearStep Clear ExactRemoval Exchange"),
    "growth.indexed-cleanup": (G, "GrowthActive GrowthPrefix"),
    "growth.boundary": (G, "GrowthClient GrowthOperation"),
    "growth.client": (M, "Client ClientRules ClientRollback ClientRetire ClientReuse ClientSource Links Witness"),
    "growth.source": ("examples/library", "mini_vector.hpp vector.cpp"),
    "growth.generated": (M, "Library Program"),
    "partial.manual": (P, "Manual Separate"),
    "partial.model": (P, "Local Model Check"),
    "partial.witness": (P, "Controls Witness"),
    "partial.primitives": ("tests/framework", "JointLoop JointDrain"),
    "partial.source": (P, "list.hpp"),
    "partial.generated": (P, "Library"),
    "engine.loops": ("Theseus/Framework", "Progress WhileVC JointLoop SeparateLoop"),
    "engine.cuts": ("Theseus/Logic", "SegmentCut"),
    "engine.cleanup": ("Theseus/Framework", "LifetimeGrowth LifetimeComposition LifetimeBoundary Retirement"),
}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def inventory():
    for case, folder, files in [("growth", G, GROWTH), ("partial", P, PARTIAL)]:
        for stem, spans in files.items():
            yield f"{folder}/{stem}.lean", case, spans
    for group, (folder, names) in WHOLE.items():
        for stem in names.split():
            yield f"{folder}/{stem}" + ("" if "." in stem else ".lean"), group, None


def digest(path):
    f = ROOT / path
    check(f.resolve(strict=True) == f and f.is_file(), "indirect input " + path)
    return hashlib.sha256(f.read_bytes()).hexdigest()


def count():
    pins = {}
    for line in Path(__file__).with_suffix(".sha256").read_text().splitlines():
        value, path = line.split("  ")
        check(path not in pins, "duplicate pin " + path)
        pins[path] = value
    files = list(inventory())
    required = [PLAN, METER] + [p for p, _, _ in files]
    check(len(set(required)) == len(required) and set(required) == set(pins), "wrong inventory")
    check(pins[METER] == "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
          "unreviewed lexical reader")
    for p in required:
        check(digest(p) == pins[p], "stale pin " + p)
    meter = runpy.run_path(str(ROOT / METER))
    row, = (r for r in meter["read"](ROOT / PLAN)["rows"] if r["id"] == "loop-cleanup")
    check(row["phase"] == 4 and row["applications"] == ["growth", "partial"] and
          row["arms"] == list(ARMS.values()) and row["charge"] == ["loop-adapters", "cleanup-adapters"],
          "changed comparison")

    # One bucket for lexical counting only. The role and path separate
    # evidence, supplied terms, handwritten source and generated imports.
    tasks, groups = [], {}
    for path, group, spans in files:
        n = len((ROOT / path).read_text().splitlines())
        start = 1
        for end, role in spans or [(n, "whole")]:
            check(start <= end <= n, "bad interval " + path)
            key = f"{path}:{start}-{end}"
            entry = dict(path=path, lines=[start, end], category="lemma")
            tasks.append(dict(id=key, corpus="comparison", kind="interaction", cost=[entry],
                              family=group, capability=role))
            groups.setdefault(group, {}).setdefault(role, []).append(key)
            start = end + 1
        check(start == n+1, "unpriced tail " + path)
    result = meter["effort"](dict(tasks=tasks, files=pins, baseline=row["id"], shared=[]), ROOT)
    costs = {k: v["authored"] for k, v in result["tasks"].items()}

    def total(keys):
        return {field: sum(costs[k][field] for k in keys) for field in ("lines", "tokens")}

    check(total(costs) == result["combined"]["authored"], "overlapping source")
    comparison = {}
    for case in row["applications"]:
        g = groups[case]
        expected = {*ARMS, "explicit", "inferred", "manual", "composed", "common", "audit", "controls"}
        check(set(g) == expected | ({"template", "debit"} if case == "growth" else set()), "wrong roles")
        common = g["common"] + g.get("template", [])
        arms = {}
        for key, name in ARMS.items():
            loop = g["inferred" if key in "LB" else "explicit"]
            cleanup = g["composed" if key in "CB" else "manual"]
            selected = loop + cleanup + g[key]
            arms[name] = {"loop-adapters": total(loop), "cleanup-adapters": total(cleanup),
                          "application": total(g[key]), "incremental": total(selected),
                          "with_common": total(common + selected)}
        comparison[case] = dict(common=total(common), arms=arms,
            new_modules=total([k for r, keys in g.items() if r != "template" for k in keys]),
            by_role={ARMS.get(k, k): total(v) for k, v in g.items()},
            ranges={k: ARMS.get(r, r) for r, keys in g.items() for k in keys})
    imports = {g: dict(total=total(groups[g]["whole"]),
                       files={k.split(":")[0]: costs[k] for k in groups[g]["whole"]}) for g in WHOLE}
    return dict(comparison=comparison, supplemental=imports, pinned_union=total(costs))


if __name__ == "__main__":
    print(json.dumps(count(), indent=2, sort_keys=True))
