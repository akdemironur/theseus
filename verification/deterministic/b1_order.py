"""Check ordered reservations. A wave finishes before the next wave starts."""
from collections import defaultdict


CONTROL = ("a5-check", "checkpoint-2", "checkpoint-4", "checkpoint-7", "checkpoint-11",
           "engine-freeze", "contract-seal", "client-seal", "transfer-publication",
           "public-score", "selection", "first-seal", "generator-controls",
           "mode-freeze", "fresh-open", "fresh-aggregate", "root-replays", "registry")
PARTS = ("boundaries", "fixed", "fixed-check", "fresh", "fresh-check")
GUARD = "no identical import pair in A5"
FIRST = ("providers", "combined-transfer", "loop-transfer")
CONFIRM = ("automatic", *FIRST, "assist")


def need(ok, why):
    if not ok:
        raise ValueError(why)


def groups(slots):
    """Atomic owners. A stopped or ineligible child still has an identity."""
    by_role = defaultdict(list)
    diagnostic = defaultdict(list)
    panel = defaultdict(list)
    for k, slot in slots.items():
        row = slot["row"]
        conditional = row == "shadow" and slot["case"] == "identical"
        need(slot["condition"] == (GUARD if conditional else None), "conditional policy")
        if row == "diagnose":
            diagnostic[slot["case"]].append(k)
        elif row in ("noise", "impact"):
            panel[row, slot["trial"], slot["arm"]].append(k)
        elif conditional:
            by_role["conditional"].append(k)
        elif row in ("invoke", "substitution", "composition") and slot["protocol"] == "compare":
            by_role[row].append(k)
        elif row in ("workflow", "overlap"):
            by_role[row].append(k)
    need({r: len(v) for r, v in by_role.items()} ==
         {"overlap": 5, "workflow": 2, "conditional": 3, "invoke": 10,
          "substitution": 6, "composition": 6}, "atomic groups")
    # One Lean tactic block produces the three ordered observations. A
    # separate execution could not retain the same unresolved metavariables.
    need(list(diagnostic) == ["award", "erase", "owner-gate", "list-gate"] and
         all([slots[k]["arm"] for k in group] == ["report", "replay", "continue"]
             for group in diagnostic.values()), "inspector order")
    # The immutable meter interleaves fresh then repeat for each target.
    # Never combine repetitions, arms or recipes into one command owner.
    need(len(panel) == 20 and all([slots[k]["output"] for k in pair] == ["fresh", "repeat"]
                                 for pair in panel.values()), "meter passes")
    owners = [*by_role.values(), *diagnostic.values(), *panel.values()]
    return {k: group for group in owners for k in group}


def validate(matrix, series, positions, parallel, requires):
    """Check completion edges separately from child and merge order."""
    def before(left, right, label):
        need(left and right and max(positions[k] for k in left) < min(positions[k] for k in right),
             "out of order " + label)

    def chain(items):
        for a, b in zip(items, items[1:]):
            before([a], [b], a + " before " + b)

    # The reader already checked exact merge order inside each series.
    for pair in requires:
        need(isinstance(pair, list) and len(pair) == 2 and all(k in positions for k in pair),
             "unknown dependency")
        chain(pair)
    inspected = series["diagnose"]
    need(len(inspected) == 12 and all(len({positions[k] for k in inspected[i:i+3]}) == 1
         for i in range(0, 12, 3)), "split inspector")
    chain(inspected[::3])
    chain(series["specification"])
    start, close = series["acceptance"]
    before(["driver-tests"], positions.keys() - {"driver-tests"}, "driver tests")
    before(positions.keys() - {close}, [close], "independent check")
    before(series["overlap"], ["a5-check"], "pilot")
    before(["a5-check"], ["checkpoint-2", *series["shadow"], *parallel], "parallel approval")
    before(series["noise"], series["impact"], "crossover")
    for row in ("noise", "impact"):
        panel = series[row]
        need(len(panel) == 20 and all(positions[a] == positions[b]
             for a, b in zip(panel[::2], panel[1::2])), "split meter owner")
        chain(panel[::2])
    checks = [f"checkpoint-{n}" for n in matrix["schedule"]["checkpoints"]]
    chain([*checks, "engine-freeze"])
    for phase, milestone in zip((2, 4, 7, 11), checks, strict=True):
        due = [k for row in matrix["rows"] if row["id"] != "preserve" and
               row.get("due", row["phase"]) <= phase for k in series[row["id"]]]
        before(due, [milestone], milestone)
    before(["checkpoint-7"], series["tutorial-preparation"], "tutorial")
    # The first four receipts follow transfer/selection.py. Preparation
    # and publication must precede the automatic attempt, even on a miss.
    chain(["engine-freeze", "contract-seal", "client-seal", "transfer-publication"])
    before(["transfer-publication"], series["automatic"], "publication before public attempt")
    before(series["automatic"], ["public-score"], "public attempt before score")
    chain(["public-score", "selection"])
    first = [k for row in FIRST for k in series[row]]
    before(["selection"], first, "selection")
    before(series["providers"], series["combined-transfer"], "combined client")
    before(first, ["first-seal"], "complete first passes")
    before(["first-seal"], series["assist"] + series["maintenance"], "assistance")
    before(series["impact"] + series["assist"] + series["maintenance"], series["decision"], "decision")
    before(series["decision"], [start], "delivery boundary")
    before([start], series["legacy"] + series["packages"] + series["workflow"] + series["confirm"]
           + series.get("review", []) + ["registry", "generator-controls"], "release gates")
    chain(["legacy/current-build", "registry"])
    before(["registry"], series["packages"], "registry before installation")
    before(series["packages"], series["workflow"], "installation")
    chain(["generator-controls", "mode-freeze"])
    campaigns = [series["mode/" + m] for m in matrix["modes"]]
    before(["mode-freeze"], [g[0] for g in campaigns], "mode freeze")
    before([g[2] for g in campaigns], ["fresh-open"], "all fixed groups")
    before(["fresh-open"], [g[3] for g in campaigns], "seed sealing")
    before([g[-1] for g in campaigns], ["fresh-aggregate"], "isolated checks")
    chain(["fresh-aggregate", "root-replays"])
