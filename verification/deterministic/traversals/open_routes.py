"""Matched Plan.run and explicit-constructor routes on the public traversal targets."""
import argparse
from itertools import permutations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import count as c

# (file, digest, [(last inclusive line, primary role, operation scope, component)])
# Context and the shared handwritten proof of Plan.run are charged to each
# standalone application. The unions below count each physical line once.
EXTRA = {
    "manual-plan": ("Manual", "dca3429379728d42fef8085744a310a043f082445fe0d999f4788919a33582ea", [
        (9, "adapter", "all", "context"), (11, "hint", "all", "options"),
        (15, "adapter", "all", "context"), (40, "proof", "all", "entry"),
        (49, "adapter", "all", "definition"), (60, "proof", "all", "projection"),
        (64, "adapter", "all", "endpoint"), (114, "proof", "all", "plan-run"),
        (120, "adapter", "scan", "selector"), (125, "adapter", "drain", "selector"),
        (130, "adapter", "partial", "selector"), (141, "proof", "-", "witness"),
        (167, "adapter", "-", "audit"), (168, "adapter", "all", "context"),
    ]),
    "constructor": ("Explicit", "6a51fc181569b9f57c34469b536fe346d3d49ec7026d60f4e51a66543afe1544", [
        (8, "adapter", "all", "context"), (10, "hint", "all", "options"),
        (13, "adapter", "all", "context"), (19, "adapter", "scan", "selector"),
        (24, "adapter", "drain", "selector"), (29, "adapter", "partial", "selector"),
        (51, "proof", "-", "witness"), (95, "adapter", "-", "audit"),
        (96, "adapter", "all", "context"),
    ]),
}


def additions(pins):
    spans = set()
    for arm, (stem, pin, parts) in EXTRA.items():
        path = f"{c.APP}partial/{stem}.lean"
        file = c.ROOT / path
        c.require(c.digest(file) == pin, "changed route " + stem)
        pins[path] = pin
        start = 1
        for end, role, op, component in parts:
            c.require(end >= start and op in c.OPERATIONS, "unpriced source")
            c.require((op == "-") == (component in {"witness", "audit"}), "unassigned component")
            spans.add(c.Span(path, start, end, role, op, arm, component))
            start = end + 1
        c.require(start == len(file.read_text().splitlines()) + 1, "incomplete route")
    return spans


def scope(previous, additions, arm, op):
    # Both manual fields and the common operation adapter are the union of
    # the one-at-a-time ablations, with their two local selectors removed.
    left = previous["hand-cost/" + op]
    right = previous["hand-ownership/" + op]
    selected = {s for s in left | right if s.component != "selector"}
    selected |= {s for s in additions if s.arms == arm and op in c.OPERATIONS[s.operations]}
    for part in ["selector", "operation", "manual-stop", "manual-cost", "manual-ownership"]:
        c.require(sum(s.component == part for s in selected) == 1, "wrong multiplicity " + part)
    c.require(not any(s.component in ("witness", "audit") for s in selected), "supplement leaked")
    c.require(any(s.component == "plan-run" for s in selected) == (arm == "manual-plan"),
              "wrong proof driver")
    return selected


def report():
    pins, meter, rows = c.inputs()
    spans = c.partition(pins, meter)
    reader = "verification/deterministic/traversals/count.py"
    pins[reader] = c.digest(c.ROOT / reader)
    c.require(pins[reader] == "adf56d4defa5a427aff97d89821a11e69136f36336f6e9b3cc4f17be88404062",
              "different original reader")
    graph = c.imports({p for p in pins if p.endswith(".lean") and p.startswith((c.APP, c.ENGINE))})
    queries = c.requests(spans, graph)
    extra = additions(pins)
    graph = c.imports(set(graph) | {s.path for s in extra})
    queries["inventory"] |= extra
    names = {arm: ["Theseus.Tests.Separate." + op.title() + "." + c.SELECTOR[arm]
                   for op in c.OPS] for arm in c.MATCHED}
    names["physical"] = ["Theseus.Tests." + c.JOINT[op].split(".")[0] + ".inferred" for op in c.OPS]
    for arm, (file, _, _) in EXTRA.items():
        tasks = {op: scope(queries, extra, arm, op) for op in c.OPS}
        for op, task in tasks.items():
            queries[arm + "/" + op] = task
        union = queries[arm] = set.union(*tasks.values())
        for order in permutations(c.OPS):
            seen = set()
            for op in order:
                queries[arm + "/order/" + "-".join(order) + "/" + op] = tasks[op] - seen
                seen |= tasks[op]
            c.require(seen == union, "lost source")
        added = {s for s in extra if s.arms == arm}
        files = {s.path for s in union}
        closure = c.closure(graph, files)
        queries[arm + "/new"] = added & union
        queries[arm + "/supplement"] = added - union
        queries[arm + "/files"] = {s for s in spans | extra if s.path in files}
        queries[arm + "/imports"] = {s for s in spans | extra if s.path in closure}
        queries["module/" + next(iter(added)).path] = added
        names[arm] = [f"Theseus.Tests.{file}." + x for x in ROOTS[arm]]
    costs, overhead = c.measure(meter, pins, queries, graph)
    for arm in EXTRA:
        for order in permutations(c.OPS):
            for label in ("authored", "mechanical"):
                total = sum(costs[arm + "/order/" + "-".join(order) + "/" + op][label]["tokens"] for op in c.OPS)
                c.require(total == costs[arm][label]["tokens"], "incorrect marginal")
    c.require((queries["manual-plan"] - extra) == (queries["constructor"] - extra), "different adapters")
    chosen = [*rows["joint"]["arms"], "physical"]
    c.require(set(chosen) == set(c.ARMS) | set(EXTRA), "missing route")
    output = {k: v for k, v in costs.items() if k.split("/")[0] in chosen}
    return dict(schema="theseus.open-traversals/1", inputs=pins, roots=names,
                costs=output, engineFiles=overhead, releaseCredit=False, performanceCredit=False)


ROOTS = {"manual-plan": ["scan", "clear", "untilKey"], "constructor": ["scan", "clear", "untilKey"]}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--against", type=Path)
    try:
        args = parser.parse_args()
        output = (json.dumps(report(), indent=2, sort_keys=True) + "\n").encode()
        if args.against:
            c.require(args.against.read_bytes() == output, "different open traversal report")
        sys.stdout.buffer.write(output)
    except (OSError, ValueError, KeyError, TypeError) as err:
        sys.exit(f"open traversal comparison failed: {err}")
