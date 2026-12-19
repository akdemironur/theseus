"""Account for the initial automatic attempts separately from interactive discharge."""
from collections import Counter
import json

LOOP = "body.range.p0.loop"
NEXT = LOOP + ".body.succ.range.p0.range.rest.range.rest.range.p0.range.p0.next"
EFFECT = "store.after.effects"
# (suffix, class, initially solved) for each application in the checked scripts.
EXPECTED = (
    ("Clearing", LOOP, "loop", [
        ("initiation", "initiation", True), ("locals", "footprint", True),
        ("cost", "cost", True), ("footprint", "footprint", False),
        ("guard", "guard", False), ("body", "body", False), ("exit", "exit", False)]),
    ("Clearing", NEXT, "advance", [
        ("preservation", "preservation", True), ("progress", "progress", True),
        ("locals", "footprint", True), ("cost", "cost", True), ("footprint", "footprint", False)]),
    ("SlotUpdate", EFFECT, "Effects.finish", [
        ("restore", "footprint", True), ("transition", "transition", True),
        ("normal", "normal", True), ("footprint", "footprint", False),
        ("events", "events", True), ("budget", "cost", True), ("cost", "cost", False)]),
)


def totals(logs):
    expected = {(module, f"{prefix}.{suffix}"): (kind, solved, "Theseus.Framework.VC."+rule)
                for module, prefix, rule, rows in EXPECTED for suffix, kind, solved in rows}
    actual = {}
    attempts, closed = Counter(), Counter()
    if logs.keys() != {"Clearing", "SlotUpdate", "Releasing"}:
        raise ValueError("wrong obligation modules")
    for module, text in logs.items():
        for line in text.splitlines():
            if not line.startswith('{"'):
                continue
            row = json.loads(line)
            if "attempt" not in row:
                continue
            key = module, row["attempt"]
            if key in actual:
                raise ValueError(f"duplicate obligation {key}")
            if type(row.get("closed")) is not bool or set(row) != {"attempt", "class", "closed", "rule"}:
                raise ValueError(f"invalid solver event {key}")
            actual[key] = row["class"], row["closed"], row["rule"]
            if expected.get(key) != actual[key]:
                raise ValueError(f"changed obligation {key} {actual[key]}")
            attempts[row["class"]] += 1
            closed[row["class"]] += int(row["closed"])
    if actual != expected or len(actual) != 19:
        raise ValueError(f"missing obligations {sorted(expected.keys() - actual.keys())}")
    return {k: [closed[k], n] for k, n in sorted(attempts.items())}
