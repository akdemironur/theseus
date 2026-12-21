#!/usr/bin/env python3
"""Data-only invalidation controls against a locally checked development output."""
import json
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from envelope import EDITS, ROOT, encode, literal, require, validate


def replace(old, new):
    def apply(value):
        require(old in value, f"control did not find {old}")
        return value.replace(old, new)
    return apply


def variants():
    cpp = "examples/deterministic/"
    count = ("native", "EditA", "files", cpp + "count.hpp")
    owner = ("native", "B", "files", cpp + "b/owner.hpp")
    client = ("proof", "sources", "tests/framework/maintenance/MaintenanceClient.lean")
    yield "A", "rename-binder", count, replace("key", "pivot")
    yield "A", "move-site", count, replace("++it;", "\n    ++it;")
    yield "A", "same-signature-operator", count, replace("!= end.address", "== end.address")
    yield "A", "reachable-definition", ("reads", "EditA", "observer", "body"), lambda _: "skip"
    yield "A", "different-import", ("proof", "modules", "MaintenanceClient", "imports"), \
        lambda xs: [*xs, "Theseus.Framework.Binding"]
    yield "A", "different-instance", client, \
        replace("namespace Maintenance", "namespace Maintenance\nlocal instance : Inhabited Nat := ⟨7⟩")
    yield "A", "different-attribute", client, replace("def Reads", "@[simp] def Reads")
    yield "A", "flags", ("native", "A", "flags"), replace("c++20", "c++23")
    yield "A", "transitive-include", ("native", "EditA", "files", cpp + "a/accumulator.hpp"), \
        replace("return value;", "return value + 1;")
    yield "B", "rename-binder", owner, replace("initial", "start")
    yield "B", "move-site", owner, replace("  void reset", "\n  void reset")
    _, old, new = EDITS["B"]
    yield "B", "add-local-and-charge", owner, replace(old.decode(), new.decode())
    yield "B", "change-layout", owner, replace("  int* ptr;", "  int tag;\n  int* ptr;")
    yield "B", "change-destructor-or-exception", owner, \
        replace("~OwnerCell() noexcept { delete ptr; }", "~OwnerCell() noexcept {}")
    yield "B", "transitive-include", ("native", "AB", "files", cpp + "b/owner.hpp"), \
        replace("return ptr;", "return nullptr;")
    yield "A", "missing-negative-lookup", ("reads", "A", "negative"), lambda _: None
    yield "A", "earlier-include", ("native", "A", "probes"), lambda xs: xs[1:]
    yield "A", "newly-preferred-rule", ("reads", "EditA", "order"), \
        lambda xs: ["Pair.Rejection.explicitKey", *xs]
    yield "A", "toolchain-identity", ("environment", "versions", "lean"), lambda s: s + " changed"
    yield "A", "stale-import", ("native", "EditA", "code"), replace('id := "d1"', 'id := "d999"')
    yield "B", "changed-ownership", ("reads", "B", "policy"), replace("Access.consume", "Access.read")
    yield "B", "changed-charge", ("plans", "B"), replace("slots/7", "slots/6")
    yield "B", "changed-exit", ("reads", "EditB", "policy"), replace("Exit.value", "Exit.fall")
    yield "A", "foreign-ordinal", ("plans", "A"), replace("[1,2]", "[2,1]")
    yield "A", "wrong-position", ("reads", "EditA", "changed", "path"), lambda xs: [*xs, 0]
    yield "B", "new-axiom", ("proof", "targets", "Maintenance.linksB"), \
        lambda pair: [pair[0], [*pair[1], "sorryAx"]]
    yield "A", "removed-term", ("proof", "terms", "Maintenance.linksA"), lambda _: None
    yield "B", "added-term", ("proof", "terms", "foreign"), lambda _: ["Unknown", []]
    yield "B", "foreign-instruction", ("run",), lambda _: "inert cache text"


def update(value, path, fn):
    head, *rest = path
    changed = dict(value)
    if rest:
        changed[head] = update(value[head], rest, fn)
    else:
        new = fn(value.get(head))
        if new is None:
            del changed[head]
        else:
            changed[head] = new
    return changed


def challenge(prior, current, path):
    events = []
    try:
        validate(prior, current, lambda kind, **row: events.append((kind, row)))
    except ValueError:
        require(len(events) == 2 and events[0][0] == "difference" and
                events[0][1]["path"] == list(path) and events[1][0] == "invalidate" and
                events[1][1]["revalidated"] == 0, f"wrong invalidation {events}")
        return events[0][1]["action"]
    raise ValueError(f"missed stale dependency at {path}")


def main(directory):
    expected = literal(directory / "envelope.json")
    report = json.loads((directory / "checked.json").read_bytes())
    require(report["bytes"] == len(encode(expected)), "incorrect input size")
    # Independently parse a relocated copy. No Lean invocation or acceptance credit.
    with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
        tmp = Path(tmp) / "tape"
        tmp.write_bytes(encode(expected))
        prior = literal(tmp)
        for part in (("native", "environment"), ("plans",)):
            validate(prior, {k: expected[k] for k in part}, None, partial=True)
        validate(prior, expected, None)
        for data in (b"[]\n", b"{}\n", b'{"version":"old"}\n',
                     b'{"version":"old","version":"theseus-edits-1"}\n',
                     b'{"version": "theseus-edits-1"}\n', b"\xff"):
            tmp.write_bytes(data)
            try:
                literal(tmp)
            except ValueError:
                continue
            raise ValueError("malformed data admitted")
    records = []
    for history in ("independent", "chronological"):
        current = expected
        for side, name, path, alter in variants():
            before = expected if history == "independent" else current
            current = update(before, path, alter)
            action = challenge(before, current, path)
            records.append(dict(history=history, side=side, control=name, path=path, action=action))
    proof = expected["proof"]
    for side, reason in (("A", "Observers.stale"), ("B", "Observers.duplicate")):
        for label, root, required in (
                ("valid-substitute", "Maintenance.links" + side,
                 ["Maintenance.twice", "Observers.retained" + side, "Maintenance.original" + side]),
                ("broken-substitute", "Maintenance.reject" + side, [reason])):
            require(root in proof["targets"] and set(required) <= set(proof["terms"][root][1]),
                    f"missing link evidence {root}")
            records.append(dict(control=label, side=side, target=root))
    print(json.dumps(dict(perHistory=len(list(variants())), malformed=6,
                          relocated=True, records=records), sort_keys=True))


if __name__ == "__main__":
    require(len(sys.argv) == 2, "supply one checked directory")
    directory = Path(sys.argv[1]).resolve()
    require(ROOT not in directory.parents and directory != ROOT, "use an external development run")
    main(directory)
