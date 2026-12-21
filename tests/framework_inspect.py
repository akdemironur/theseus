"""Read the actual Lean inspection events and follow each proof frontier."""
from argparse import ArgumentParser
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests/framework/Inspect.lean"
sys.path.insert(0, str(ROOT / "scripts"))
from axiom_report import check_axioms

# A zero-premise proof closes its node. None denotes a probe or failed replay.
STEPS = {
    "award": [((), None), ((), 1)],
    "both": [((), 2), ((0,), None), ((1,), 0)],
    "branch": [((), 3), ((1,), None), ((2,), 0), ((0,), 0)],
    "dropped": [((), None)],
    "sibling": [((0,), None)],
    "short": [((), None), ((), 0)],
    "taken": [((), None), ((), 1), ((0,), 0)],
    "unsupported": [((), None)],
}
ERRORS = {"award": "Tactic `assumption` failed", "branch": "Type mismatch",
          "dropped": "missing or foreign child", "sibling": "assigned another metavariable",
          "short": "Tactic `apply` failed", "taken": "Type mismatch",
          "unsupported": "expected Effects.statement"}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def render(name, path):
    components = ("Theseus", "Tests", "Inspect", name)
    root = "".join(f"s{len(x.encode())}:{x}" for x in components)
    return "v1/" + root + "/" + ".".join(map(str, path))


def tree(name, event):
    initial = [(0,), (1,)] if name == "sibling" else [()]
    live = initial.copy()
    displayed = {}

    def visit(row, path):
        require(path in live and row["occurrence"] == render(name, path)
                and row["path"] == list(path), "unbound occurrence")
        parent = None if path in initial else render(name, path[:-1])
        require(row["parent"] == parent, "unbound parent")
        require(row["target"] and row["expanded"] and row["phase"] and row["details"]["role"],
                "empty obligation")
        indices = [d["index"] for d in row["locals"]]
        require(indices == sorted(set(indices)) and indices and all(
            d["kind"] and d["binder"] and d["type"] for d in row["locals"]), "local telescope")
        require(displayed.setdefault(path, row) == row, "changed unresolved goal")

    failed = 1 if name == "branch" else None if name == "both" else 0
    require(event["schema"] == 2 and event["firstFailure"] == failed, "first failure")
    for i, ((path, count), attempt) in enumerate(zip(STEPS[name], event["trials"], strict=True)):
        visit(attempt["before"], path)
        probe = name in ("award", "both", "branch", "short", "taken") and count is None
        require(attempt["alternative"] is probe and attempt["committed"] is (count is not None),
                "probe versus commit")
        if i == failed:
            require(attempt["proof"] is None and attempt["failure"].startswith(ERRORS[name]),
                    "unrelated failure")
            continue
        require(attempt["failure"] is None, "unexpected failure")
        children = [path + (j,) for j in range(count or 0)]
        require(attempt["proof"]["requiredChildren"] == [render(name, p) for p in children],
                "children")
        if not probe:
            k = live.index(path)
            live[k:k+1] = children
    for row, path in zip(event["remaining"], live, strict=True):
        visit(row, path)


def verify(events):
    data = dict(zip(STEPS, events, strict=True))
    for name, event in data.items():
        tree(name, event)
    award = data["award"]
    body, = award["remaining"]
    require(award["trials"][1]["proof"]["head"] == "Theseus.Framework.Definition.refSpec" and
            body["declaration"]["key"] == '"_Z5awardRi"' and
            "Definition.link" in body["declaration"]["evidence"] and
            body["details"]["role"] == "reference body", "award selection")
    path = "examples/library/award.hpp"
    line = (ROOT / path).read_text().splitlines()[3]
    require(line.strip() == "score = score + 3;", "award source")
    start, end = line.index("score") + 1, line.index("3") + 1
    require((body["first"], body["last"]) == (f"{path}:4:{start}", f"{path}:4:{end}"), "award site")
    yes, = data["branch"]["remaining"]
    require(yes["label"] == "branch.positive" and yes["path"] == [1], "branch scope")
    left, right = data["sibling"]["remaining"]
    require(left["label"] == right["label"] == "equal" and left["target"] == right["target"],
            "distinct equal goals")
    for name, head in (("short", "short"), ("taken", "more")):
        row = data[name]["trials"][1]
        details = row["before"]["details"]
        require(row["proof"]["head"] == "Theseus.Framework.Automatic.Right." + head and
                details["role"] == "short circuit" and
                ("nat_lit 0" in details["charge"] if name == "short" else details["charge"] == "d"),
                "guard charge or rule")


def field_pairs(pairs):
    require(len(dict(pairs)) == len(pairs), "duplicate field")
    return dict(pairs)


def check(log):
    source = FIXTURE.read_text().replace("#print axioms Theseus.", "#print axioms ")
    require(check_axioms(source, log, "Theseus") == 9, "missing audit")
    events = [json.loads(line, object_pairs_hook=field_pairs)
              for line in log.splitlines() if line.startswith("{")]
    verify(events)
    for name, reason, mutate in (
        ("award", "award site", lambda e: e["remaining"][0].update(first="different")),
        ("both", "probe versus commit", lambda e: e["trials"][1].update(committed=True)),
        ("branch", "children", lambda e: e["trials"][0]["proof"]["requiredChildren"].pop()),
        ("branch", "unbound parent", lambda e: e["remaining"][0].update(parent=None)),
        ("dropped", "unrelated failure", lambda e: e["trials"][0].update(failure="budget")),
        ("sibling", "unbound occurrence", lambda e: e["remaining"].reverse()),
        ("short", "changed unresolved goal", lambda e: e["trials"][1]["before"].update(expanded="x")),
        ("taken", "first failure", lambda e: e.update(firstFailure=None)),
    ):
        changed = deepcopy(events)
        mutate(changed[list(STEPS).index(name)])
        try:
            verify(changed)
        except ValueError as exc:
            if str(exc) != reason:
                raise
        else:
            raise ValueError(f"accepted {name} mutation {reason}")
    print("Checked 8 inspection blocks, 9 axiom reports and 8 rejected report mutations")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path, help="inspect an existing log without executing Lean")
    args = parser.parse_args()
    if args.log:
        check(args.log.read_text())
    else:
        output = subprocess.check_output(["lake", "env", "lean", "-j1", str(FIXTURE)],
                                         text=True, cwd=ROOT, timeout=240)
        check(output)
