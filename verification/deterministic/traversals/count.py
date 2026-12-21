"""Price reviewed physical line unions in a bounded public development scope."""
import argparse
import csv
from dataclasses import dataclass
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
METER = "scripts/framework_measure.py"
METER_PIN = "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33"
APP = "tests/framework/"
ENGINE = "Theseus/Framework/"
OPS = ("scan", "drain", "partial")
MATCHED = ("joint", "separate", "hand-cost", "hand-ownership")
ARMS = (*MATCHED, "physical")
OPERATIONS = {**{x: (x,) for x in OPS}, "all": OPS, "list": OPS[1:], "-": ()}
ROUTES = {**{x: (x,) for x in ARMS}, "all": ARMS, "matched": MATCHED,
          "split": MATCHED[1:], "hand": MATCHED[2:], "-": ()}
JOINT = dict(scan="JointSearch.invoke", drain="JointDrain.clear", partial="JointPartial.drainUntil")
SELECTOR = dict(zip(MATCHED, ("joint", "independent", "handCost", "handOwnership"), strict=True))
EXPECTED = {"manual-plan", "boundaries", "traversal", "projection", "witness", "controls", "audit", "native"}


def require(condition, why):
    if not condition:
        raise ValueError(why)


def digest(path):
    require(path.resolve(strict=True) == path and path.is_file(), f"indirect file {path}")
    return sha256(path.read_bytes()).hexdigest()


def inputs():
    pins = {}
    for line in (HERE / "inputs.sha256").read_text().splitlines():
        value, path = line.split("  ")
        require(path not in pins and not Path(path).is_absolute() and ".." not in Path(path).parts,
                "duplicate or indirect pin")
        require(digest(ROOT / path) == value, "changed source " + path)
        pins[path] = value
    require(pins[METER] == METER_PIN and digest(HERE / "ranges.tsv") == pins[str((HERE / "ranges.tsv").relative_to(ROOT))],
            "unreviewed lexical reader or ranges")
    # Only the pinned legacy meter is loaded. Its CLI and panel are never invoked.
    meter = runpy.run_path(str(ROOT / METER))
    selected = json.loads((HERE.parent / "matrix/plan.json").read_text())["rows"]
    rows = {row["id"]: row for row in selected if row["id"] in ("physical", "joint")}
    for row in rows.values():
        require(tuple(row["applications"]) == OPS and row["phase"] == 3, "changed selection")
    require(set(rows["joint"]["arms"]) == {*MATCHED, "manual-plan", "constructor"}
            and rows["physical"]["arms"] == ["manual-plan", "constructor", "inferred"], "changed arms")
    return pins, meter, rows


@dataclass(frozen=True, order=True)
class Span:
    path: str
    start: int
    end: int
    category: str
    operations: str
    arms: str
    component: str

    def entry(self):
        return dict(path=self.path, lines=[self.start, self.end], category=self.category)


def partition(pins, meter):
    lengths = {p: len((ROOT / p).read_text().splitlines())
               for p in pins if p.startswith(APP) and p.endswith(".lean")}
    ends, spans = {}, set()
    with (HERE / "ranges.tsv").open() as source:
        for row in csv.DictReader(source, delimiter="\t"):
            path = APP + row["file"] + ".lean"
            start, end = ends.get(path, 0) + 1, int(row["end"])
            require(path in lengths and start <= end <= lengths[path], "invalid interval " + path)
            ends[path] = end
            op, arm, component = row["operations"], row["arms"], row["component"]
            require(op in OPERATIONS and arm in ROUTES and
                    (arm == "-") == (op == "-") == (component in EXPECTED), "invalid range assignment")
            kind = row["category"]
            require(kind in meter["AUTHORED"] | {"generated"} and
                    (kind == "generated") == (component == "native"), "invalid cost category")
            spans.add(Span(path, start, end, kind, op, arm, component))
    require(ends == lengths, "unassigned source lines")
    require({s.component for s in spans if s.arms == "-"} == EXPECTED, "missing supplement")
    return spans


def imports(files):
    """Only simple direct imports among the reviewed application and engine files."""
    modules = {p[:-5].replace("/", "."): p for p in files}
    graph = {}
    for rel in sorted(files):
        names = [line.split()[1] for line in (ROOT / rel).read_text().splitlines() if line.startswith("import ")]
        graph[rel] = {modules[n] for n in names if n in modules}
    return graph


def closure(graph, files):
    result = set(files)
    while True:
        added = set().union(*(graph[f] for f in result)) - result
        if not added:
            return result
        result |= added


def requests(spans, graph):
    batches = {}
    def put(key, selected):
        require(key not in batches and selected, "missing or repeated charge " + key)
        batches[key] = set(selected)

    def parts(key, selected):
        put(key, selected)
        for component in sorted({s.component for s in selected}):
            put(key + "/" + component, {s for s in selected if s.component == component})

    def whole(key, selected):
        paths = {s.path for s in selected}
        put(key + "/files", {s for s in spans if s.path in paths})
        reached = closure(graph, paths)
        put(key + "/imports", {s for s in spans if s.path in reached})

    operations = {arm: {op: {s for s in spans if arm in ROUTES[s.arms] and op in OPERATIONS[s.operations]}
                        for op in OPS} for arm in ARMS}
    for arm, tasks in operations.items():
        full = set().union(*tasks.values())
        parts(arm, full)
        whole(arm, full)
        for op, selected in tasks.items():
            key = f"{arm}/{op}"
            parts(key, selected)
            whole(key, selected)
            require(sum(s.component == "operation" for s in selected) == 1, "missing or duplicate operation")
            require(sum(s.component == "selector" for s in selected) == int(arm in MATCHED),
                    "missing or duplicate adapter")
            for which in ("cost", "ownership"):
                require(any(s.component == "manual-" + which for s in selected) == (arm == "hand-" + which),
                        "ablation leaked across arms")
        # A marginal is charged to the operation that first introduces each line.
        for order in permutations(OPS):
            seen = set()
            for op in order:
                put(arm + "/order/" + "-".join(order) + "/" + op, tasks[op] - seen)
                seen |= tasks[op]
            require(seen == full, "order lost charges")
    for op in OPS:
        common = set.intersection(*(operations[arm][op] for arm in ARMS))
        put("common/" + op, common)
        direct = {s for s in operations["joint"][op] if not s.path.endswith("/Separate.lean")}
        put("direct/" + op, direct)
    for key in ["common", "direct"]:
        put(key, set().union(*(batches[key + "/" + op] for op in OPS)))
    whole("direct", batches["direct"])
    put("matched", set().union(*(batches[a] for a in MATCHED)))
    put("matchedCommon", set.intersection(*(batches[a] for a in MATCHED)))
    put("applications", batches["matched"] | batches["physical"])
    extra = {s for s in spans if s.arms == "-"}
    require(batches["applications"] == spans - extra, "unexpected excluded lines")
    parts("supplement", extra)
    put("development", {s for s in spans if s.component != "manual-plan"})
    put("inventory", spans)
    for path in sorted({s.path for s in spans}):
        put("module/" + path, {s for s in spans if s.path == path})
    return batches


def lexical(meter, path):
    src = (ROOT / path).read_text()
    stripped = meter["strip_comments"](src, Path(path).suffix)
    return dict(lines=len(src.splitlines()), tokens=len(meter["WORD"].findall(stripped)))


def measure(meter, pins, requests, graph):
    # Give the original meter all overlapping groups together. Its global
    # category map rejects inconsistent uses. Only its task subtotals and
    # deduplicated aggregate have meaning for these artificial group IDs.
    engine = sorted(p for p in graph if p.startswith(ENGINE))
    inv = dict(baseline="public-development-only", files=pins,
               tasks=[dict(id=name, family="loop", kind="body", capability="traversal", corpus="comparison",
                           cost=[s.entry() for s in sorted(group)]) for name, group in requests.items()],
               shared=[dict(path=p, category="shared") for p in engine])
    priced = meter["effort"](inv, ROOT)
    groups = priced["tasks"]
    require(groups["inventory"] == priced["combined"], "union disagrees with inventory")
    for arm in ARMS:
        for order in permutations(OPS):
            for kind in ("mechanical", "authored"):
                for unit in ("lines", "tokens"):
                    amounts = [groups[arm + "/order/" + "-".join(order) + "/" + op][kind][unit] for op in OPS]
                    require(sum(amounts) == groups[arm][kind][unit], "nonadditive order")
    overhead = {path: lexical(meter, path) for path in engine}
    require(priced["infrastructure"]["shared"] ==
            {k: sum(x[k] for x in overhead.values()) for k in ("lines", "tokens")}, "engine inventory")
    # A file with the same text in two paths is still two handwritten implementations.
    for path in sorted(p for p in graph if p.startswith(APP)):
        row = groups["module/" + path]
        require(row.get("authored", row.get("generated")) == lexical(meter, path), "lexer disagreement")
    return groups, overhead


def retained_search(meter, pins):
    """Keep the existing search.body side table visible outside the development slice."""
    files = json.loads((ROOT / "verification/cost-policy.json").read_text())["files"]["search.body"]
    require(all(row["path"].startswith("Theseus/Applications/Seek/") for row in files), "changed side charge")
    task = dict(id="search.body", family="Search", kind="body", capability="loop", corpus="comparison", cost=files)
    inv = dict(baseline="public-development-only", files=pins, tasks=[task], shared=[])
    return dict(entries=files, costs=meter["effort"](inv, ROOT)["combined"],
                whole={p: lexical(meter, p) for p in sorted({row["path"] for row in files})})


def report():
    pins, meter, rows = inputs()
    spans = partition(pins, meter)
    graph = imports({p for p in pins if p.endswith(".lean") and p.startswith((APP, ENGINE))})
    batches = requests(spans, graph)
    costs, engines = measure(meter, pins, batches, graph)
    names = {}
    for arm in ARMS:
        names[arm] = {op: "Theseus.Tests." + (f"Separate.{op.title()}.{SELECTOR[arm]}" if arm in MATCHED
                     else JOINT[op].split(".")[0] + ".inferred") for op in OPS}
    # Generic modules stay visible even in a sensitivity that bills every
    # engine line to the application. Joint's comparison wrapper imports
    # SeparateLoop. Show both that import and direct joint separately.
    overhead = {}
    for key in [*ARMS, "direct", "development"]:
        reached = closure(graph, {s.path for s in batches[key]})
        extra = sorted(reached & engines.keys())
        overhead[key] = dict(modules=extra, **{k: sum(engines[p][k] for p in extra) for k in ("lines", "tokens")})
    return dict(schema="theseus.traversals.lexical/1", inputs=pins, selections=rows, roots=names,
                meter=METER, costs=costs, engineFiles=engines, engineImports=overhead,
                retainedSearch=retained_search(meter, pins),
                imports={p: sorted(imports) for p, imports in graph.items()},
                partialHeader=lexical(meter, APP + "partial/list.hpp"),
                unavailable=["matched manual-plan", "matched constructor", "transitive user closure",
                             "proof reconstruction", "replay", "link", "adequacy"],
                automaticCredit=False, performanceCredit=False, panelCredit=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--against", type=Path, help="require identical bytes to this retained report")
    args = parser.parse_args()
    try:
        rendered = json.dumps(report(), sort_keys=True, indent=2, ensure_ascii=False) + "\n"
        if args.against:
            require(args.against.read_bytes() == rendered.encode(), "different retained report")
        sys.stdout.buffer.write(rendered.encode())
    except (ValueError, KeyError, OSError, TypeError) as err:
        sys.exit(f"traversal review failed: {err}")
