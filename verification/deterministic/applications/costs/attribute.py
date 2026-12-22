"""Intersect existing primary categories with the resolved public source union."""
from collections import defaultdict
from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from bindings import ROOT, count, require
import spans

POLICY = "47b1d2bea5d8302f970a709ca198a184aab018e9add86a93c0f0ce74a1396308"
D = count.BASE
INVENTORY = "verification/inventory.json"
TRUST = {
    INVENTORY: "bfa1d111fd12c32d505f8bb115d049ac2fe418374c9cfd965b8c9e5c8d003dc8",
    D + "view-cost/count.py": "dd5e8cc2af275b5c57b5497c9e87a857972508bce5619035b0ca3c12902454c1",
    D + "view-cost/inputs.sha256": "72b7dd072aa62512c964a3f3d147c797f2e4c00c1a63afcc60392693710633e9",
    D + "pair/substitution-cost/count.py": "518f2c6aa772d147b6a56696029c11ebc0ca3a1c0f8fc9fcfcc3e328c5b005d6",
    D + "pair/substitution-cost/inputs.sha256": "cb8ba49d961de244fc3b483cc7ed3bc7285f300f03e4b917ef1b8e790bdc5e8b",
    D + "traversals/inputs.sha256": "f802a8b21f06f8451020c53db2255dba1f59b38d83ac4ce07b3120f1372bc5eb",
}


def checked(path, digest):
    raw = path.read_bytes()
    require(path.resolve() == path and count.digest(raw) == digest, "input drift " + str(path))
    return raw


def identity(graph):
    """Pin the full graph except the measured values of digest-only inputs."""
    def stable(path, item):
        if path in graph["hashOnly"]:
            return {**item, "lines": None, "tokens": None, "sha256": None}
        return item

    return count.digest(count.canonical({
        **graph, "sourceSet": None, "hashPrice": {**graph["hashPrice"], "lines": None, "tokens": None},
        "sources": {p: stable(p, row) for p, row in graph["sources"].items()}}))


def verify_graph(graph):
    require(identity(graph) == POLICY, "unreviewed closure")
    files = graph["sources"]
    hashed = set(graph["hashOnly"])
    root = ROOT / D / "development"
    require({str(p.relative_to(ROOT)) for p in root.glob("*.py")} - graph["python"].keys() == hashed,
            "catalog inventory")
    for reader, digest in graph["readers"].items():
        checked(HERE / reader, digest)
    _, _, meter = count.readers()
    for path, entry in files.items():
        if path.startswith("generated/"):
            continue
        raw = checked(ROOT / path, entry["sha256"])
        if path in hashed:
            text = raw.decode()
            price = len(meter["WORD"].findall(meter["strip_comments"](text, ".py")))
            require((entry["lines"], entry["tokens"]) == (len(text.splitlines()), price)
                    and type(entry["lines"]) is type(entry["tokens"]) is int, "digest-only price " + path)
    total = count.totals(files, hashed)["python"]
    require(count.canonical(total) == count.canonical(graph["hashPrice"]), "digest-only subtotal")
    hashes = {p: row["sha256"] for p, row in files.items()}
    require(graph["sourceSet"] == count.digest(count.canonical(hashes)), "full source set")
    return count.digest(count.canonical(graph))


def read_graph(path):
    raw = path.read_bytes()
    graph = json.loads(raw)
    require(raw == count.canonical(graph), "noncanonical closure")
    return graph


def labels(records, words):
    for path, digest in TRUST.items():
        checked(ROOT / path, digest)
    _, walk, meter = count.readers()
    claims, selection = defaultdict(dict), defaultdict(dict)
    rejected, shared = {}, set()

    def add(key, source, category, active=None):
        path, i = key
        if path not in words:
            return
        require(1 <= i <= len(words[path]), "outside source " + path)
        name = {"spec": "specification", "lemma": "domain"}.get(category, category)
        require(name in spans.CORE or name in spans.OTHER, "unknown category " + name)
        require(claims[key].setdefault(source, name) == name, "contradictory source label")
        if active is not None:
            require(selection[key].setdefault(source, active) is active, "contradictory source scope")

    rows, anchors, maps, _ = spans.load()
    _, reviewed = spans.expand(rows, maps, meter)
    spans.coverage(anchors, reviewed)
    for key, (cat, _, _, _) in reviewed.items():
        require(key[0] in words, "missing assigned source")
        add(key, "review", cat)

    views = runpy.run_path(str(ROOT / D / "view-cost/count.py"))
    pins, _, _ = views["load"]()
    counts = {p: line_tokens(views["checked"](p), meter) for p in pins if p.endswith(".lean")}
    for family, splits in json.loads(views["checked"](views["MAP"])).items():
        data, _ = views["partition"](family, splits, counts)
        for key, (cat, mask, _, _) in data.items():
            add(key, "views", cat, mask != "x")

    pair = runpy.run_path(str(ROOT / D / "pair/substitution-cost/count.py"))
    _, blocks, groups, text, _, _ = pair["load"]()
    data, _ = pair["partition"](blocks, groups, text, meter)
    for key, (cat, owners, _, _) in data.items():
        add(key, "pair", cat, bool(owners))

    pins, _, _ = walk["inputs"]()
    for span in walk["partition"](pins, meter):
        for i in range(span.start, span.end + 1):
            add((span.path, i), "walk", span.category, span.arms != "-")

    book = json.loads((ROOT / INVENTORY).read_bytes())
    for row in book["tasks"]:
        for entry in row["cost"]:
            path = entry["path"]
            if path not in records:
                continue
            expected, current = book["files"][path], records[path]["sha256"]
            if expected != current:
                rejected[path] = [expected, current]
                continue
            first, last = entry["lines"]
            require(1 <= first <= last, "invalid declaration interval")
            for i in range(first, last + 1):
                add((path, i), "inventory", entry["category"])
    for entry in book["shared"]:
        path = entry["path"]
        if path not in words:
            continue
        require(entry["category"] == "shared" and book["files"][path] == records[path]["sha256"],
                "changed historic support " + path)
        start, end = entry.get("lines", [1, len(words[path])])
        require(1 <= start <= end <= len(words[path]), "shared interval")
        shared.update((path, i) for i in range(start, end + 1))
    return claims, rejected, selection, shared


def line_tokens(raw, meter):
    text = raw.decode()
    lines = meter["strip_comments"](text, ".lean").split("\n")
    return [len(meter["WORD"].findall(s)) for s in lines[:len(text.splitlines())]]


def status(marked, choices):
    if "review" in choices:
        require(marked == (choices["review"] == "generated"), "generated marker")
        return "assigned"
    if marked:
        return "marked"
    if len(set(choices.values())) > 1:
        return "disputed"
    if choices.keys() & {"views", "pair"}:
        return "extension"
    if "walk" in choices:
        return "traversal"
    return "declaration" if choices else "unknown"


def report(graph):
    graph_id = verify_graph(graph)
    records = {p: s for p, s in graph["sources"].items()
               if p.endswith(".lean") and (s["expandedClosure"] or s["sharedClosure"])}
    _, _, meter = count.readers()
    words = {p: line_tokens(checked(ROOT / p, s["sha256"]), meter)
             for p, s in records.items() if not p.startswith("generated/")}
    # External translations were pinned by the resolved graph. They have no handwritten spans.
    claims, rejected, selection, shared = labels(records, words)
    groups, disagreements, ranges, data = defaultdict(set), set(), {}, {}
    for path in sorted(records):
        row, intervals = records[path], []
        if path not in words:
            require(row["kind"] == "generatedLean" and path in graph["origins"], "unmarked output")
            continue
        line = words[path]
        require((len(line), sum(line)) == (row["lines"], row["tokens"]), "price drift " + path)
        for i, n in enumerate(line, 1):
            key = path, i
            options = claims.get(key, {})
            state = status(row["kind"] == "generatedLean", options)
            if state == "assigned" and len(set(options.values())) > 1:
                disagreements.add(key)
            groups[state].add(key)
            if state not in {"disputed", "unknown", "marked"}:
                data[key] = options.get("review") or next(iter(options.values())), (), (), n
            selected = selection.get(key, {})
            if intervals and intervals[-1][3:] == [state, options, selected, key in shared]:
                intervals[-1][1] = i
                intervals[-1][2] += n
            else:
                intervals.append([i, i, n, state, options, selected, key in shared])
        ranges[path] = intervals

    def stats(keys):
        return dict(files=len({p for p, _ in keys}), lines=len(keys),
                    tokens=sum(words[p][i-1] for p, i in keys))

    def alternative(source):
        table = {k: (claims[k][source], (), (), words[k[0]][k[1]-1]) for k in groups["disputed"]}
        return spans.price(table, table)

    whole = {p for p, seq in ranges.items() if all(r[3] == "extension" for r in seq)}
    certain = groups["assigned"] | groups["extension"]
    active = {k for k in groups["extension"] if any(selection[k].get(src) for src in ("views", "pair"))}
    retained = groups["assigned"] | active
    scopes = {}
    for src in ("views", "pair", "walk"):
        scopes[src] = {label: stats({k for k, d in selection.items() if d.get(src) is flag})
                       for flag, label in ((True, "selected"), (False, "outside"))}

    def membership(keys):
        return {name: spans.price(data, {k for k in keys if name in records[k[0]]["expandedClosure"]})
                for name in graph["expanded"]["tasks"]}

    totals = {name: stats(keys) for name, keys in groups.items()}
    totals["externalTranslations"] = graph["all"]["overlay"]
    for unit in ("lines", "tokens"):
        full = graph["all"]["whole"]
        require(sum(v[unit] for v in totals.values()) ==
                full["generatedLean"][unit] + full["unmarkedLean"][unit], "partition " + unit)
    require(spans.price(data, groups["assigned"]) == graph["all"]["reviewed"], "assignment drift")
    return dict(schema="theseus.source-categories/2", closure=graph_id, policy=POLICY, manifests=TRUST,
                columns=["first", "last", "tokens", "status", "claims", "upstream", "historicShared"], files=ranges,
                excludedInventory=rejected, totals=totals, retainedDisagreements=stats(disagreements),
                assignedAndExtension=spans.price(data, certain),
                byTask=membership(certain), upstream=scopes,
                activeExtension=spans.price(data, active), assignedAndActive=spans.price(data, retained),
                outsideExtension=spans.price(data, groups["extension"] - active),
                activeByTask=membership(retained),
                historicShared=stats(shared), sharedByStatus={s: stats(keys & shared) for s, keys in groups.items()},
                categories={name: spans.price(data, groups[name])
                            for name in ("assigned", "extension", "declaration", "traversal")},
                completeFiles=spans.price(data, {k for k in groups["extension"] if k[0] in whole}),
                alternatives={src: alternative(src) for src in ("views", "inventory")},
                fullAttribution=None, acceptance=False)


if __name__ == "__main__":
    arg, = sys.argv[1:]
    sys.stdout.buffer.write(count.canonical(report(read_graph(Path(arg)))))
