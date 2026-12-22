"""Classify the remaining new or changed Lean files in the application graph.

The ledger covers whole files. No discount follows from a path, an import,
an earlier shared label, or the presence of a module in two tasks.
"""
from collections import defaultdict
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import attribute as a
from bindings import count, require, ROOT
import spans

REV = "3ad4f147fc360b54f6ecb357b85a3d14c4752df7"
TREE = "18b395be0cc84bc85188f7768ae6bc13e47352b3"
# The ledger identifies the recorded run. Read the same Lean blobs from this checkout.
SOURCE_REV = "2340ec346b87c879bb8b8e635107e545394e567b"
SOURCE_TREE = "a0805e2ddee79633c9946ddbb6c4c229ed8c5fff"
CATEGORIES = dict(s="setup", c="specification", m="model", r="representation", i="invariant",
                  d="domain", p="proof", a="adapter", h="hint", z="audit")
LEDGER = HERE / "support.json"
PIN = "ff1f577628fcc84d428152b6fbf32f013107ad405ae72a3b0ef374facf0a9956"


def original(paths):
    """Hash only the named public blobs from the fixed tree, without checking it out."""
    def git(*args, payload=None):
        return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=ROOT, input=payload)

    require(git("rev-parse", SOURCE_REV + "^{tree}").decode().strip() == SOURCE_TREE, "unexpected source tree")
    index = {}
    for item in git("ls-tree", "-rz", SOURCE_TREE).split(b"\0"):
        if not item:
            continue
        meta, path = item.split(b"\t", 1)
        mode, kind, oid = meta.split()
        if path.decode() in paths:
            require(kind == b"blob" and mode in {b"100644", b"100755"}, "unexpected source entry")
            index[path.decode()] = oid
    stream = git("cat-file", "--batch", payload=b"".join(h + b"\n" for h in index.values()))
    off, result = 0, dict.fromkeys(paths)
    for path, oid in index.items():
        last = stream.index(b"\n", off)
        name, kind, size = stream[off:last].split()
        require((name, kind) == (oid, b"blob"), "wrong blob " + path)
        off = last + 1
        end = off + int(size)
        require(stream[end:end+1] == b"\n", "short blob " + path)
        result[path] = count.digest(stream[off:end])
        off = end + 1
    require(off == len(stream), "trailing source data")
    return result


def read_ledger():
    raw = a.checked(LEDGER, PIN)
    ledger = json.loads(raw)
    require(raw == (json.dumps(ledger, indent=2) + "\n").encode(), "noncanonical support ledger")
    return ledger


def layer(graph, categories, ledger, verify_history=False):
    files = graph["sources"]
    unknown = {p: [(i, j) for i, j, _, state, *_ in parts if state == "unknown"]
               for p, parts in categories["files"].items() if any(r[3] == "unknown" for r in parts)}
    table = ledger["files"]
    require(ledger["revision"] == REV and ledger["tree"] == TREE, "source anchor")
    require(set(table) <= unknown.keys(), "already assigned or unrelated source")
    # The immutable graph pins the current bytes. For unchanged paths that
    # hash is also the original. Only the six replacements need two hashes.
    history = {p: table[p]["old"] if p in table else files[p]["sha256"] for p in unknown}
    require(count.digest(count.canonical(history)) == ledger["history"], "unreviewed original")
    if verify_history:
        require(original(unknown.keys()) == history, "source history differs")
    _, _, meter = count.readers()
    data, members, groups, details = {}, defaultdict(set), defaultdict(set), {}
    for path, item in table.items():
        info = files[path]
        require(info["kind"] == "unmarkedLean" and unknown[path] == [(1, info["lines"])],
                "requires unclassified whole file " + path)
        require(item["old"] != info["sha256"] == item["current"], "edition mismatch " + path)
        age = "changed" if item["old"] else "added"
        words = a.line_tokens(a.checked(ROOT / path, item["current"]), meter)
        tags = item["tags"]
        require(len(tags) == len(set(tags)) and len(tags) >= 2 and
                tags[0] in ("application", "framework", "logic", "example", "tool") and
                set(tags[1:]) <= {"physical", "math", "binding", "audit", "helper", "witness", "control"},
                "support tags " + path)
        tasks = info["expandedClosure"]
        start, spans_here, lines = 1, [], set()
        for token in item["ranges"].split():
            match = re.fullmatch(r"([1-9][0-9]*):([a-z])", token)
            require(match and match[2] in CATEGORIES, "unexpected support code " + token)
            end, label = int(match[1]), CATEGORIES[match[2]]
            require(start <= end <= len(words), "support end " + path)
            spans_here.append([start, end, label, sum(words[start-1:end])])
            for i in range(start, end + 1):
                k = path, i
                data[k] = label, tuple(tasks), tuple(tags), words[i-1]
                lines.add(k)
            start = end + 1
        require(start == len(words)+1 and sum(words) == info["tokens"], "support tail " + path)
        for task in tasks:
            members[task].update(lines)
        for label in (age, tags[0], "frequency-" + str(len(tasks))):
            groups[label].update(lines)
        details[path] = dict(edition=age, sha256=item["current"], original=item["old"],
                             tags=tags, intervals=spans_here, tasks=tasks, price=spans.price(data, lines))
    return data, members, groups, details


def report(graph, categories, ledger, verify_history=False):
    require(count.canonical(a.report(graph)) == count.canonical(categories), "application map differs")
    require(count.canonical(ledger) == count.canonical(read_ledger()), "support substitutions")
    data, tasks, groups, files = layer(graph, categories, ledger, verify_history)
    order = [row["id"] for row in spans.load()[0]]
    require(set(order) == graph["expanded"]["tasks"].keys(), "application order")
    total = set(data)
    require(set.union(*(tasks[k] for k in order)) == total, "unreached supplement")
    price = spans.price(data, total)
    raw = categories["totals"]["unknown"]
    rest = {k: raw[k] - price["total"][k] for k in ("lines", "tokens")}
    rest["files"] = raw["files"] - len(files)
    require(rest["tokens"] >= categories["historicShared"]["tokens"], "overlap with older support")
    require(all(not any(r[6] for r in categories["files"][p]) for p in files), "shared support in supplement")
    primary = categories["assignedAndExtension"]
    union = {}
    for role in set(price) | set(primary):
        union[role] = {unit: price.get(role, {}).get(unit, 0) + primary.get(role, {}).get(unit, 0)
                       for unit in ("lines", "tokens")}
    for unit in ("lines", "tokens"):
        separate = sum(categories["totals"][key][unit] for key in ("disputed", "declaration", "traversal"))
        require(union["handwritten"][unit] + rest[unit] + separate ==
                graph["all"]["whole"]["unmarkedLean"][unit], "handwritten source union")
    return dict(schema="theseus.support-cost/1", graph=categories["closure"], ledger=PIN,
                categories=count.digest(count.canonical(categories)), history=ledger["history"],
                historyChecked=verify_history,
                files=files, supplemental=price, pricedUnion=union, retainedUnknown=rest,
                groups={k: spans.price(data, keys) for k, keys in groups.items()},
                byTask={k: spans.price(data, tasks[k]) for k in order},
                forward=spans.incremental(data, tasks, order), order=order,
                backward=spans.incremental(data, tasks, reversed(order)),
                fullAttribution=None, acceptance=False)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("graph", type=Path)
    cli.add_argument("categories", type=Path)
    cli.add_argument("--check-history", action="store_true", help="inspect the recorded Git tree")
    args = cli.parse_args()
    graph = a.read_graph(args.graph)
    raw = args.categories.read_bytes()
    categories = json.loads(raw)
    require(raw == count.canonical(categories), "noncanonical category input")
    sys.stdout.buffer.write(count.canonical(report(graph, categories, read_ledger(), args.check_history)))
