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

GRAPH = "f9d07941e4989f3cb475be41a3cb155a5d83b82d52c3068fcff4c9be4c835c64"
D = count.BASE
INVENTORY = "verification/inventory.json"
TRUST = {
    INVENTORY: "bfa1d111fd12c32d505f8bb115d049ac2fe418374c9cfd965b8c9e5c8d003dc8",
    D + "view-cost/count.py": "2d25afb65b3ead60d1d81236cacda498b6e791db35fcb4c7db75f781fb34da00",
    D + "view-cost/inputs.sha256": "e1b4020c55a0f11b4f2156991a1a9a9cb1227b03adfd094c2f9b4a0e1c2c7de7",
    D + "pair/substitution-cost/count.py": "fa2174d376d2f7fca9850a00413200f1890ef0bb4236658c835373965fa6c908",
    D + "pair/substitution-cost/inputs.sha256": "cab5a4b5c9bbfd857024e858762cae84645f149061f1e2ab8a482005c8219216",
    D + "traversals/inputs.sha256": "c94571211cb3d6e8ee8e1bdd299b43e9a70998bf57d5b1e5f647496c89371333",
}


def checked(path, digest):
    raw = path.read_bytes()
    require(path.resolve() == path and count.digest(raw) == digest, "input drift " + str(path))
    return raw


def labels(records, words):
    for path, digest in TRUST.items():
        checked(ROOT / path, digest)
    _, walk, meter = count.readers()
    claims = defaultdict(dict)
    rejected = {}

    def add(key, source, category):
        path, i = key
        if path not in words:
            return
        require(1 <= i <= len(words[path]), "outside source " + path)
        name = {"spec": "specification", "lemma": "domain"}.get(category, category)
        require(name in spans.CORE or name in spans.OTHER, "unknown category " + name)
        require(claims[key].setdefault(source, name) == name, "contradictory source label")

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
        for key, (cat, _, _, _) in data.items():
            add(key, "views", cat)

    pair = runpy.run_path(str(ROOT / D / "pair/substitution-cost/count.py"))
    _, blocks, groups, text, _, _ = pair["load"]()
    data, _ = pair["partition"](blocks, groups, text, meter)
    for key, (cat, _, _, _) in data.items():
        add(key, "pair", cat)

    pins, _, _ = walk["inputs"]()
    for span in walk["partition"](pins, meter):
        for i in range(span.start, span.end + 1):
            add((span.path, i), "walk", span.category)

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
    return claims, rejected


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
    records = {p: s for p, s in graph["sources"].items()
               if p.endswith(".lean") and (s["expandedClosure"] or s["sharedClosure"])}
    _, _, meter = count.readers()
    words = {p: line_tokens(checked(ROOT / p, s["sha256"]), meter)
             for p, s in records.items() if not p.startswith("generated/")}
    # External translations were pinned by the resolved graph. They have no handwritten spans.
    claims, rejected = labels(records, words)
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
            if intervals and intervals[-1][3:] == [state, options]:
                intervals[-1][1] = i
                intervals[-1][2] += n
            else:
                intervals.append([i, i, n, state, options])
        ranges[path] = intervals

    def stats(keys):
        return dict(files=len({p for p, _ in keys}), lines=len(keys),
                    tokens=sum(words[p][i-1] for p, i in keys))

    def alternative(source):
        table = {k: (claims[k][source], (), (), words[k[0]][k[1]-1]) for k in groups["disputed"]}
        return spans.price(table, table)

    whole = {p for p, seq in ranges.items() if all(r[3] == "extension" for r in seq)}
    certain = groups["assigned"] | groups["extension"]
    totals = {name: stats(keys) for name, keys in groups.items()}
    totals["externalTranslations"] = graph["all"]["overlay"]
    for unit in ("lines", "tokens"):
        full = graph["all"]["whole"]
        require(sum(v[unit] for v in totals.values()) ==
                full["generatedLean"][unit] + full["unmarkedLean"][unit], "partition " + unit)
    require(spans.price(data, groups["assigned"]) == graph["all"]["reviewed"], "assignment drift")
    return dict(schema="theseus.source-categories/1", closure=GRAPH, manifests=TRUST,
                columns=["first", "last", "tokens", "status", "claims"], files=ranges,
                excludedInventory=rejected, totals=totals, retainedDisagreements=stats(disagreements),
                assignedAndExtension=spans.price(data, certain),
                byTask={name: spans.price(data, {k for k in certain if name in records[k[0]]["expandedClosure"]})
                        for name in graph["expanded"]["tasks"]},
                categories={name: spans.price(data, groups[name])
                            for name in ("assigned", "extension", "declaration", "traversal")},
                completeFiles=spans.price(data, {k for k in groups["extension"] if k[0] in whole}),
                alternatives={src: alternative(src) for src in ("views", "inventory")},
                fullAttribution=None, acceptance=False)


if __name__ == "__main__":
    arg, = sys.argv[1:]
    sys.stdout.buffer.write(count.canonical(report(json.loads(checked(Path(arg).resolve(), GRAPH)))))
