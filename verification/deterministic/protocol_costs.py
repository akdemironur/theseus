"""Read-only phase 10 source inventory. Run python3 -I -B on this file.

Incremental costs are authored ranges at a fixed cut, including statements.
Both sides import the same modules. Keep whole support, including handwritten
proofs behind generated applications, visible once outside those deltas.
This is a lexical comparison, not dependency, inference or timing evidence.
"""
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
METER = "scripts/framework_measure.py"
PLAN = "verification/deterministic/matrix/plan.json"
T, F = "tests/framework/protocol", "Theseus/Framework"
C, A = "Theseus/Library/Concurrent", "Theseus/Applications"

# Inclusive ends, in source order. Namespace delimiters belong to their
# contents. The manual counter induction used in protected is charged once
# under counters. Both protected arms use identity replay and price balance.
SPLITS = {
    "counters": ("ProtocolCompare", [
        (9, "common.inputs"), (46, "explicit.induction"), (48, "generated.application"),
        (50, "reports"), (51, "common.end")]),
    "prefix": ("ProtocolPrefixCompare", [
        (22, "common.steps"), (27, "explicit.extension"), (53, "common.report-client"), (58, "common.cell-history"), (70, "common.fifo-history"),
        (105, "explicit.assembly"), (168, "explicit.cell"), (256, "explicit.fifo"),
        (258, "explicit.end"), (273, "inferred.assembly"), (274, "inferred.cell"),
        (275, "inferred.fifo"), (278, "inferred.end"), (284, "reports"), (285, "common.end")]),
    "protected": ("ProtocolProtectedCompare", [
        (43, "common.frame"), (48, "explicit.frame"), (53, "generated.frame"),
        (84, "common.paid-certificate"), (98, "explicit.history"), (110, "explicit.application"),
        (118, "generated.application"), (122, "common.cell"), (126, "common.fifo"),
        (127, "explicit.cell"), (128, "generated.cell"), (129, "explicit.fifo"),
        (130, "generated.fifo"), (144, "reports"), (145, "common.end")]),
}

# Whole files by role. Concurrent is the earlier imported scheduler and
# application layer, not all sequential operation proofs or core semantics.
WHOLE = {
    "engine.counters": (F, "ProtocolCounters"),
    "engine.prefix": (F, "ProtocolReplay ProtocolIdentity ProtocolReturns"),
    "engine.protected": (F, "ProtocolCharge ProtocolLoan ProtocolStep ProtocolSafety ProtocolTotals"),
    "projection": (F, "ProtocolSchedule"),
    "projection-examples": (T, "ProtocolCompressed ProtocolCompressedAudit"),
    "clients": (T, "ProtocolOpen ProtocolLink"),
    "release-frame": (T, "ProtocolFrame ProtocolFrameLink ProtocolFrameAudit"),
    "realization": (T, "ProtocolDelivery ProtocolQuota ProtocolShuffle ProtocolEnumeration"),
    "realization-links": (T, "ProtocolFinish ProtocolRealize"),
    "realization-controls": (T, "ProtocolCases ProtocolRealizeAudit"),
    "commits": (T, "ProtocolCommits ProtocolLive"),
    "commit-links": (T, "ProtocolCommitLink ProtocolCommitRecords"),
    "commit-controls": (T, "ProtocolCommitCases ProtocolLiveCuts ProtocolCommitAudit"),
    "examples": (T, "ProtocolExamples ProtocolWitness ProtocolPaths ProtocolEqual ProtocolEqualLink"),
    "controls": (T, "ProtocolControls"),
    "links-audits": (T, "ProtocolDeps ProtocolMeasure ProtocolClosure ProtocolEqualAudit "
                       "ProtocolPrefixAudit ProtocolProtectedAudit"),
    "earlier.machine": (C, "Guard Machine MachineRace Race RaceHB Scheduler ScheduleWorkers"),
    "earlier.rules": (C, "Protocol Boundary Contract Invariant Lock Preservation Progress WP Adequacy Recovery"),
    "earlier.history": (C, "History HistoryIntervals HistoryLinear HistoryFIFO"),
    "earlier.cell": (C, "CellEntry CellSyntax"),
    "earlier.fifo": (C, "FifoArguments FifoCleanup FifoClient FifoEntry FifoExtract FifoHistory FifoLink "
                      "FifoMethod FifoModel FifoRefinement FifoRules FifoRun FifoSource FifoWitness "
                      "Setup SetupLeave SetupPre SetupPost"),
    "earlier.adapters": (F, "Critical Parallel ParallelResult Scheduled"),
    "earlier.applications": (A, "CellCompat CellContract CellImplementation CellLink CellProgram CellSafety "
                              "CellWitness ScopedWitness QueueParallel QueueAPI"),
    "translation": (C, "CellLibrary CellProgram Program"),
    "specimens": ("examples/library", "cell.cpp cell.hpp parallel.cpp queue.hpp"),
}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def inventory():
    for row, (stem, spans) in SPLITS.items():
        yield f"{T}/{stem}.lean", row, spans
    for group, (folder, stems) in WHOLE.items():
        for name in stems.split():
            yield f"{folder}/{name}" + ("" if "." in name else ".lean"), group, None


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
    required = [METER, PLAN] + [p for p, _, _ in files]
    check(len(required) == len(set(required)) and set(required) == set(pins), "wrong inventory")
    check(pins[METER] == "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
          "unreviewed lexical reader")
    for p in required:
        check(digest(p) == pins[p], "stale pin " + p)
    meter = runpy.run_path(str(ROOT / METER))
    rows = [r for r in meter["read"](ROOT / PLAN)["rows"] if r["id"] in SPLITS]
    check([r["id"] for r in rows] == list(SPLITS), "wrong comparison rows")

    # The lexical reader unions by path and line. Use one neutral bucket
    # solely for physical lines and token counts, including generated files.
    tasks, ranges, groups = [], {}, {}
    for p, group, spans in files:
        n = len((ROOT / p).read_text().splitlines())
        start = 1
        for end, label in spans or [(n, p)]:
            check(start <= end <= n, "invalid partition " + p)
            key = group + "/" + label
            ranges[key] = [start, end]
            entry = dict(path=p, lines=[start, end], category="lemma")
            tasks.append(dict(id=key, corpus="comparison", cost=[entry],
                              family=group, capability=group, kind="protocol"))
            groups.setdefault(group, []).append(key)
            start = end + 1
        check(start == n + 1, "unpriced tail " + p)
    result = meter["effort"](dict(baseline="public protocol sources", files=pins,
                                  tasks=tasks, shared=[]), ROOT)
    costs = {k: v["authored"] for k, v in result["tasks"].items()}

    def total(keys):
        return {field: sum(costs[k][field] for k in keys) for field in ("lines", "tokens")}

    check(total(costs) == result["combined"]["authored"], "overlapping ranges")
    comparison = {}
    for row in rows:
        name = row["id"]
        keys = groups[name]
        labels = {k: k.split("/")[1].split(".")[0] for k in keys}
        check(row["phase"] == 10 and row["applications"] == ["cell", "fifo"] and
              set(labels.values()) == {"common", "reports", *row["arms"]}, "wrong arms " + name)
        parts = {part: total([k for k in keys if labels[k] == part]) for part in set(labels.values())}
        comparison[name] = dict(source=f"{T}/{SPLITS[name][0]}.lean",
                                matrix_charge=row["charge"], totals=parts,
                                ranges={k.split("/")[1]: dict(span=ranges[k], **costs[k]) for k in keys})
    whole = {g: dict(total=total(keys), files={k.split("/", 1)[1]: costs[k] for k in keys})
             for g, keys in groups.items() if g in WHOLE}
    return dict(comparison=comparison, whole=whole, pinned_union=total(costs))


if __name__ == "__main__":
    print(json.dumps(count(), indent=2, sort_keys=True))
