"""Validate and expand reserved Phase 0 obligations. No experiment is run here."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parents[1] / "continuation"))
from predecessor import canonical, digest, key, read, require, same

PLAN = HERE / "plan.json"
PIN = "3be08a162ac4c81660537a387d71e974cb8b8189be70f120243e752a769a293d"
PANEL = HERE.parent / "panel/direct-v1.json"
CHECKPOINTS = (0, 2, 4, 7, 11, 13)
HELD = {"transfer", "synthesis", "transfer-edits"}
THEOREMS = {"joint": 3, "transport": 8, "reuse": 11}


def unique(values, label):
    require(values and len(set(values)) == len(values), f"missing or duplicate {label}")


def due(row):
    return row.get("due", row["phase"])


def orders(protocol, arms):
    for n in range(1, protocol["repeats"] + 1):
        reverse = protocol["order"] == "alternating" and n % 2 == 0
        yield n, arms[::-1] if reverse else arms


def check_panel(plan, rows, panel):
    same(plan["launch"], panel["revision"], "direct comparison revision")
    same(plan["limits"]["stress"], panel["limits"]["stress"], "stress dimensions")
    p = plan["limits"]["paired"]
    same([p["cases"], p["commandHeartbeats"], p["leanWorkers"], p["fileOrImportSeconds"]],
         [panel["limits"][k] for k in ("cases", "heartbeats", "lean_threads", "seconds")],
         "paired budgets")
    schedule = []
    for label in ("noise", "impact"):
        row = rows[label]
        same(row["protocol"], "paired", f"{label} timing")
        protocol = plan["protocols"]["paired"]
        same(protocol["passes"], panel["passes"], "repeat policy")
        schedule.extend(dict(id=f"{label}-{n}", order=arms)
                        for n, arms in orders(protocol, row["arms"]))
    same(schedule, panel["schedule"], "panel crossover")


def validate(plan, panel):
    same(plan["version"], 1, "matrix version")
    same(plan["schedule"]["checkpoints"], list(CHECKPOINTS[1:-1]), "checkpoints")
    same(plan["protocols"]["paired"],
         dict(repeats=5, order="alternating", lane="serial", passes=["fresh", "repeat"]),
         "paired protocol")
    cases = plan["cases"]
    for name, case in cases.items():
        require(case["cohort"] in plan["cohorts"], f"{name} cohort")
        if case["cohort"] in HELD:
            same(sorted(case), ["cohort", "family", "selection"], f"{name} binding too early")
        if "source" in case:
            path = canonical(ROOT / case["source"])
            require(path.is_relative_to(ROOT) and path.is_file(), f"{name} anchor")
    ids = [r["id"] for r in plan["rows"]]
    unique(ids, "row")
    rows = dict(zip(ids, plan["rows"], strict=True))
    same(sorted({r["phase"] for r in rows.values()}), list(range(14)), "phase coverage")
    same(sorted(plan["outcomes"]), list("1234567") + ["integrated"], "outcomes")
    for outcome, gates in plan["outcomes"].items():
        require(set(gates) <= rows.keys(), f"missing outcome {outcome}")
    same({k:r["phase"] for k, r in rows.items() if r["kind"] == "theorem"},
         THEOREMS, "mandatory theorem")
    same(plan["mandatoryTheorems"], list(THEOREMS), "theorem gates")
    for name in plan["sharedTrial"]:
        require(name in rows and due(rows[name]) <= 11, "shared trial missing or late")
    used, modes = set(), set()
    for name, row in rows.items():
        for field in ("arms", "applications", "charge", "replay", "controls"):
            unique(row[field], f"{name} {field}")
        apps = set(row["applications"])
        require(apps <= cases.keys(), f"{name} unknown application")
        used.update(apps)
        require(row["input"] in plan["classes"] and row["judgment"].strip(), f"{name} meaning")
        require(row["protocol"] in plan["protocols"], f"{name} protocol")
        require(row.get("start", row["phase"]) <= row["phase"] <= due(row) <= 13, f"{name} phase")
        if row["mode"] != "internal":
            modes.add(row["mode"])
        if row["kind"] in {"mechanism", "theorem"}:
            require(len({cases[c]["family"] for c in apps}) >= 2, f"{name} second use")
        if row["kind"] == "stress":
            same(row["sizes"], plan["limits"]["stress"], f"{name} sizes")
        if any(cases[c]["cohort"] in HELD for c in apps):
            require(row["phase"] == 12, f"{name} pre-freeze transfer")
        if "edits" in row:
            same(sorted(row["edits"]), sorted(apps), f"{name} edit cases")
        for control in row["controls"]:
            test, sep, case = control.partition("@")
            stage, colon, reason = test.partition(":")
            require(stage and colon and reason and (not sep or case in apps), f"{name} control")
    same(sorted(used), sorted(cases), "unassigned applications")
    same(sorted(modes), sorted(plan["modes"]), "public mode campaigns")
    same(rows["infer"]["applications"], rows["candidate"]["applications"], "synthesis panel")
    require(len(rows["infer"]["applications"]) == 6, "six public loops")
    same(rows["public"]["applications"], rows["diagnostic-test"]["applications"], "blinded panel")
    require(len(rows["public"]["applications"]) == 11 and len(rows["invoke"]["applications"]) == 5
            and set(rows["invoke"]["applications"]) <= set(rows["public"]["applications"]),
            "public task coverage")
    for name in ("invalidation", "edit", "reuse", "editor"):
        same(rows[name]["applications"], ["edit-a", "edit-b"], f"{name} paired edits")
    for name in ("edit", "reuse"):
        same(rows[name]["protocol"], "paired", f"{name} protocol")
    for name, n in (("providers", 3), ("combined-transfer", 1), ("loop-transfer", 4)):
        require(len(rows[name]["applications"]) == n and rows[name]["protocol"] == "first",
                f"{name} denominator")
    check_panel(plan, rows, panel)


def load():
    same(digest(PLAN), PIN, "frozen matrix")
    plan = read(PLAN)
    same(plan["launch"], read(HERE.parent / "baseline-policy.json")["launch"], "launch revision")
    validate(plan, read(PANEL))
    return plan


def cells(row, plan, decision):
    """One slot per ordered arm. Trial identity is shared only across matched arms."""
    profile = "paired" if decision else row["protocol"]
    protocol = plan["protocols"][profile]
    for case in row["applications"]:
        controls = [c.partition("@")[0] for c in row["controls"]
                    if "@" not in c or c.endswith("@" + case)]
        unique(controls, f"{row['id']} controls on {case}")
        for history in row.get("histories", [None]):
            for edit in row.get("edits", {}).get(case, [None]):
                for size in row.get("sizes", [None]):
                    for trial, arms in orders(protocol, row["arms"]):
                        match = dict(row=row["id"], case=case, edit=edit, history=history,
                                     size=size, trial=trial, protocol=profile)
                        for position, arm in enumerate(arms):
                            for repeat in row.get("passes", protocol.get("passes", ["first"])):
                                identity = dict(**match, arm=arm, order=position, output=repeat)
                                yield dict(**identity, slot=key(identity),
                                           cohort=plan["cases"][case]["cohort"],
                                           lane=protocol["lane"], controls=controls,
                                           input=row.get("inputs", {}).get(case, row["input"]),
                                           replay=row["replay"], policy=key(row),
                                           condition=row.get("condition", {}).get(case))


def expand(plan, checkpoint=13, decisions=()):
    require(checkpoint in CHECKPOINTS, "checkpoint")
    ready = [r for r in plan["rows"] if due(r) <= checkpoint]
    if decisions:
        unique(decisions, "decisions")
        require(set(decisions) <= {r["id"] for r in ready if r["protocol"] == "compare"},
                "invalid decision selection")
    slots = []
    for row in ready:
        slots.extend(cells(row, plan, False))
        if row["id"] in decisions:
            slots.extend(cells(row, plan, True))
    unique([r["slot"] for r in slots], "trial slots")
    return dict(version=plan["version"], checkpoint=checkpoint, matrix=key(plan),
                status="planned", decisions=sorted(decisions), slots=slots)


def reconcile(expected, actual):
    same(sorted(actual), sorted(expected), "matrix fields")
    for field in expected.keys() - {"slots"}:
        same(actual[field], expected[field], field)
    require(len(expected["slots"]) == len(actual["slots"]), "changed denominator")
    for i, (left, right) in enumerate(zip(expected["slots"], actual["slots"], strict=True)):
        same(left, right, f"slot {i} of {left['row']}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", type=int, choices=CHECKPOINTS, default=13)
    parser.add_argument("--decision", action="append", default=[], metavar="ROW",
                        help="reserve an additional full paired series for a performance decision")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--expand", action="store_true")
    mode.add_argument("--check-expanded", type=Path)
    args = parser.parse_args()
    plan = load()
    expected = expand(plan, args.checkpoint, args.decision)
    if args.expand:
        print(json.dumps(expected, sort_keys=True, separators=(",", ":")))
        return
    if args.check_expanded:
        reconcile(expected, read(canonical(args.check_expanded)))
    rows = Counter(s["row"] for s in expected["slots"])
    print(f"Planning only, through phase {args.checkpoint}, {len(rows)} rows, "
          f"{sum(rows.values())} reserved arm slots, SHA-256 {key(expected)}")


if __name__ == "__main__":
    require(sys.flags.isolated and sys.dont_write_bytecode, "use python3 -I -B")
    main()
