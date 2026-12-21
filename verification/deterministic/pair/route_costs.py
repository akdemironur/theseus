"""Static paired line charges, independent of the proof builder."""
import collections
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PLAN = "verification/deterministic/matrix/plan.json"
METER = "scripts/framework_measure.py"
ARMS = dict(zip("PMST", ("prefix-rebuild", "manual-parameterization", "stable-name", "transport"),
                strict=True))
# Each tuple gives the inclusive end, arm mask and role. * means all arms.
# Items with no end consume the remaining lines. A dash is outside the
# matched operational task but stays in the whole-file accounting.
SPLITS = {
    "DirectA": [(24, "PMS", "target-binding"), (32, "-", "controls"),
                (35, "M", "target-binding"), (49, "-", "controls"),
                (64, "PMS", "resource"), (92, "P", "rebuild"),
                (101, "PMS", "resource"), (111, "P", "rebuild"),
                (134, "PMS", "resource"), (150, "P", "rebuild"), (None, "-", "local-cut")],
    "DirectB": [(22, "PMS", "target-binding"), (24, "M", "target-binding"),
                (30, "-", "controls"), (32, "P", "rebuild"), (48, "-", "controls"),
                (52, "PMS", "resource"), (53, "P", "rebuild"), (68, "PMS", "resource"),
                (93, "P", "rebuild"), (103, "PMS", "resource"), (129, "P", "rebuild"),
                (160, "PMS", "resource"), (190, "P", "rebuild"), (None, "-", "local-cut")],
    "GeneralA": [(116, "MS", "generalized"), (125, "MS", "target-binding"),
                 (129, "MS", "application"), (133, "M", "application"), (None, "-", "controls")],
    "GeneralB": [(131, "MS", "generalized"), (135, "MS", "target-binding"),
                 (139, "MS", "application"), (143, "M", "application"), (None, "-", "controls")],
    "PrefixBinding": [(55, "P", "target-binding"), (None, "-", "audit")],
    "Stable": [(167, "S", "normalizer"), (191, "S", "target-binding"), (None, "-", "audit")],
    "Shift": [(26, "*", "selection"), (39, "T", "embedding"), (None, "-", "controls")],
    "TransportSource": [(53, "T", "local-source"), (99, "T", "closure"), (132, "T", "map-action"),
                        (147, "*", "selection"), (170, "T", "map-action"),
                        (229, "T", "application"), (None, "-", "resumption")],
    "Transported": [(43, "T", "application"), (None, "-", "resumption")],
    "LinkedShift": [(23, "T", "embedding"), (49, "-", "local-cut"),
                    (59, "T", "application"), (None, "-", "resumption")],
    "CombinedMethods": [(21, "*", "client"), (34, "T", "map-action"),
                        (41, "T", "application"), (62, "*", "client"),
                        (69, "T", "application"), (123, "*", "client"), (None, "-", "audit")],
    "ShiftClients": [(22, "*", "client"), (None, "-", "controls")],
    "ShiftRoutes": [(14, "*", "client"), (16, "P", "target-binding"),
                    *[(n, a, "application") for n, a in zip((22, 26, 30, 34), ARMS, strict=True)],
                    *[(n, a, "link") for n, a in zip((37, 40, 43, 46), ARMS, strict=True)],
                    (None, "-", "audit")],
    "ShiftResults": [(26, "*", "witness"),
                     *[(n, a, "link") for n, a in zip((31, 36, 41, 46), ARMS, strict=True)],
                     (None, "-", "audit")],
}
WHOLE = {
    ("*", "source-proof"): "Accumulator OwnerDestroy",
    ("*", "selection"): "PairBindings",
    ("*", "client"): "CombinedClient CombinedOpen CombinedBindings CombinedLinks CombinedIssue "
                     "CombinedStart CombinedFacts CombinedDeclare CombinedTotal",
    ("*", "witness"): "CombinedWitness",
    ("T", "closure"): "AdvanceRegion DestroyRegion",
    ("-", "controls"): "StableControls",
    ("-", "audit"): "ShiftAudit TransportDeps",
    ("-", "resumption"): "TransportWitness",
    ("-", "engine"): "Binding Shift ShiftLink ShiftInverse Transport TransportBody TransportMemory TransportRegion",
}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def source_files():
    root = Path("tests/framework")
    for stem in SPLITS:
        sub = ("clients" if stem == "CombinedMethods" else "" if
               stem in {"Shift", "LinkedShift", "Transported", "TransportSource"} else "shift")
        yield root / sub / f"{stem}.lean", SPLITS[stem]
    for (mask, role), stems in WHOLE.items():
        for stem in stems.split():
            folder = (Path("Theseus/Framework") if role == "engine" else
                      HERE.relative_to(ROOT) if stem == "PairBindings" else
                      root / "shift" if stem in {"ShiftAudit", "StableControls"} else
                      root / "clients" if stem.startswith("Combined") else root)
            yield folder / f"{stem}.lean", [(None, mask, role)]


def read():
    files = list(source_files())
    charges = {p.as_posix(): spans for p, spans in files}
    check(len(charges) == len(files), "file with two partitions")
    pins = {}
    for line in (HERE / "routes.sha256").read_text().splitlines():
        value, path = line.split("  ")
        check(path not in pins, "duplicate pin")
        pins[path] = value
    check(set(pins) == set(charges) | {METER, PLAN}, "wrong set of inputs")
    check(pins[METER] == "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
          "unreviewed lexical reader")
    for path, digest in pins.items():
        f = ROOT / path
        check(f.resolve(strict=True) == f and hashlib.sha256(f.read_bytes()).hexdigest() == digest,
              "changed file " + path)
    rows = [r for r in json.loads((ROOT / PLAN).read_text())["rows"] if r["id"] == "transport"]
    check(len(rows) == 1 and rows[0]["phase"] == 8 and rows[0]["applications"] == ["api-a", "api-b"]
          and rows[0]["arms"] == list(ARMS.values()), "changed comparison")
    return charges, runpy.run_path(str(ROOT / METER)), rows[0]


def confirm_unions(files, meter, result):
    """Rebuild four unions from the original line ranges using the inventory reader."""
    tasks = []
    for key, name in (*ARMS.items(), ("*", "shared"), ("all", "scope")):
        cost = []
        for path, spans in files.items():
            start = 1
            last = len((ROOT / path).read_text().splitlines())
            for stop, mask, _ in spans:
                stop = last if stop is None else stop
                if key == "all" or mask == "*" or key in mask:
                    # A single authored bucket, solely to compare lexical totals.
                    cost.append(dict(path=path, lines=[start, stop], category="lemma"))
                start = stop + 1
        tasks.append(dict(id=name, corpus="comparison", family="pair",
                          capability="transport", kind="link", cost=cost))
    inventory = dict(tasks=tasks, shared=[], baseline="public pair",
                     files={p: meter["digest"](ROOT / p) for p in files})
    other = meter["effort"](inventory, ROOT)["tasks"]
    check(other["scope"]["authored"]["tokens"] == result["entire_reviewed_scope"], "scope mismatch")
    check(other["shared"]["authored"]["tokens"] == result["common_total"], "common mismatch")
    for name, row in result["arms"].items():
        check(other[name]["authored"]["tokens"] == row["with_common"], "union mismatch " + name)


def count():
    files, meter, row = read()
    arms = {a: collections.Counter() for a in ARMS}
    whole, extra, shared = {}, collections.Counter(), collections.Counter()
    for path, spans in sorted(files.items()):
        text = (ROOT / path).read_text()
        lines = meter["strip_comments"](text, ".lean").split("\n")[:len(text.splitlines())]
        counts = [len(meter["WORD"].findall(s)) for s in lines]
        check(len(counts) == len(text.splitlines()), "lost line in " + path)
        whole[path] = sum(counts)
        prev = 0
        for end, mask, label in spans:
            if end is None:
                end = len(counts)
            check(prev < end <= len(counts), "bad interval in " + path)
            amount = sum(counts[prev:end])
            prev = end
            if mask == "-":
                extra[label] += amount
                continue
            if mask == "*":
                shared[label] += amount
                mask = "".join(ARMS)
            check(mask and set(mask) <= ARMS.keys() and len(set(mask)) == len(mask), "bad mask")
            for a in mask:
                arms[a][label] += amount
        check(prev == len(counts), "unpriced tail in " + path)
    result = {}
    for a, costs in arms.items():
        check(all(costs[k] > 0 for k in ("source-proof", "application", "link", "client", "witness")),
              "missing common cost")
        delta = costs - shared
        check((a == "T") == bool(costs["closure"]) and (a == "S") == bool(costs["normalizer"])
              and (a == "P") == bool(costs["rebuild"]) and (a in "MS") == bool(costs["generalized"]),
              "wrong arm")
        result[ARMS[a]] = dict(components=delta, incremental=delta.total(), with_common=costs.total())
    check(set(row["charge"]) <= set().union(*arms.values()), "missing matrix charge")
    report = dict(id=row["id"], common=shared, common_total=shared.total(), arms=result,
                  supplement=extra, files=whole, entire_reviewed_scope=sum(whole.values()))
    confirm_unions(files, meter, report)
    return report


if __name__ == "__main__":
    print(json.dumps(count(), indent=2, sort_keys=True))
