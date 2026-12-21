"""Validate the two proof commands after the caller removes Lake prefixes.

Input must preserve all diagnostic lines, in order. This reader establishes
neither input identity nor that Lake actually recompiled the module.
"""
from pathlib import Path
import runpy

# Resolve the reviewed reader explicitly, even when a different check.py
# is already imported in the Lake driver.
_READER = runpy.run_path(str(Path(__file__).resolve().parents[1] / "choice/check.py"))
_CASES = {case.name: case for case in _READER["CASES"]}
_COSTS = _READER["COSTS"]
_require, _same, _nat = (_READER[k] for k in ("require", "same", "nat"))


def _reopened(row, root, helpers):
    """The tape and local implication each have a replay/validation pair."""
    events = row["intervals"]
    _require(type(events) is list and len(events) == 7 + helpers, "subproof intervals")
    expr = events[-3]
    cursor = expr["start"]
    charges = {}
    for role, pair in (("receipt", events[:2]), ("local", events[2:4])):
        charges[role] = {}
        for phase, event in zip(("replay", "validation"), pair, strict=True):
            a, b = event["start"], event["stop"]
            _same(event, dict(start=a, stop=b, phase=phase, ok=True), "subproof event")
            _require(_nat(a) and _nat(b) and cursor <= a < b <= expr["stop"], "replay order")
            cursor = b
            charges[role][phase] = b - a
    # Apply the existing one-pair checker to the local pair and all kernel
    # work. The receipt is still inside elaboration. Restore both markers
    # in the report and check the two additive counters against the input.
    projected = dict(row, intervals=events[2:], **charges["local"])
    report = _READER["spans"](projected, root, "reuse", helpers)
    for phase in ("replay", "validation"):
        report["costs"][phase] += charges["receipt"][phase]
        _same(row[phase], report["costs"][phase], "subproof " + phase)
    return dict(report, intervals=events, charges=charges)


def read(case, arm, lines):
    """Return checked command reports, column sums and policy visit count."""
    _require(type(case) is str and case in _CASES, "unknown case")
    _require(arm in ("direct", "subproof"), "unknown arm")
    _require(type(lines) is list and len(lines) == (5 if arm == "direct" else 4)
             and all(type(s) is str and s.splitlines() == [s] for s in lines), "diagnostic lines")
    task = _CASES[case]
    try:
        if arm == "direct":
            _, (parent, getter), attempts = _READER["records"]("\n".join(lines), task, "resolve")
        else:
            first, second = task.roots()
            _same(lines[1::2], [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                               for n in (first, second)], "axiom coverage")
            p, g = map(_READER["parse"], lines[::2])
            parent = _reopened(p, first, int(task.side == "B"))
            getter = _READER["spans"](g, second, "reuse", 0)
            attempts = []
        _require(parent["stop"] <= getter["start"], "overlapping commands")
        totals = {k: parent["costs"][k] + getter["costs"][k] for k in _COSTS}
        _require(totals["search"] + totals["checking"] + totals["elaboration"] == totals["raw"],
                 "disjoint command costs")
        return dict(parent=parent, getter=getter, totals=totals, visits=len(attempts))
    except (KeyError, TypeError, IndexError, RecursionError) as exc:
        raise ValueError("malformed command record") from exc
