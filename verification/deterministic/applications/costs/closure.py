"""Measure the public source graph after resolving imports, without building proofs."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from bindings import INPUT, ROOT, SOURCE_SET, count, headers, physical, reconcile, requests, require
import driver_sources
import spans
import translations


def source(key, generated):
    return generated / key[len(INPUT):] if key.startswith(INPUT) else ROOT / key


def measure(path, files, generated, meter):
    src = source(path, generated)
    require(src.is_file() and src == src.resolve(), "indirect file " + path)
    raw = src.read_bytes()
    digest = count.digest(raw)
    if path in files:
        require(digest == files[path]["sha256"], "changed source " + path)
        return
    text = raw.decode()
    deps = count.imports(meter, text) if path.endswith(".lean") else []
    stripped = meter["strip_comments"](text, src.suffix)
    files[path] = dict(kind=count.kind(path, text), sha256=digest, imports=deps,
                       lines=len(text.splitlines()), tokens=len(meter["WORD"].findall(stripped)))


def accounting(files, members, review, data):
    """Charge every reviewed line in a selected file. Retain unclassified costs."""
    assigned = spans.price(data, {k for k in data if k[0] in members})
    whole = count.totals(files, members)
    todo = count.totals(files, members - review)["unmarkedLean"]
    for unit in ("lines", "tokens"):
        reviewed = assigned.get("handwritten", {}).get(unit, 0)
        require(reviewed + todo[unit] == whole["unmarkedLean"][unit], "Lean partition " + unit)
    return dict(whole=whole, reviewed=assigned, unclassifiedLean=todo,
                overlay=count.totals(files, {p for p in members if p.startswith(INPUT)})["generatedLean"])


def summary(files, groups, review, data):
    all_files = set.union(*groups.values())
    summary = count.summary(files, groups)
    added, seen = {}, set()
    for task, members in groups.items():
        added[task] = count.totals(files, members - seen)
        seen.update(members)
    return dict(frequency=summary, incremental=added, union=accounting(files, all_files, review, data),
                tasks={k: accounting(files, g, review, data) for k, g in groups.items()})


def scoped(rows, graph, shared, data, closure):
    assigned = {row["id"]: set() for row in rows}
    for (path, _), (_, owners, _, _) in data.items():
        for owner in owners:
            assigned[owner].add(path)

    def paths(roots):
        return {physical(k) for k in closure(graph, roots)}

    declared, expanded = {}, {}
    for row in rows:
        name = row["id"]
        _, direct, roots = count.selected(row)
        require(direct <= assigned[name], "unassigned evidence")
        declared[name] = paths(roots)
        expanded[name] = paths(roots | assigned[name])
    return declared, expanded, paths(set(shared))


def report(generated):
    app, traversal, meter = count.readers()
    rows, anchors, maps, _ = spans.load()
    reviewed, data = spans.expand(rows, maps, meter)
    spans.coverage(anchors, data)
    base = count.report()
    require(base["sourceSet"] == SOURCE_SET, "unreviewed source set")
    files = base["sources"]
    native, inputs, emitted = translations.sources(generated)
    py, py_sites, hash_only = driver_sources.sources(rows, traversal["closure"])

    for path in sorted(set(py) | hash_only | set(inputs) | {INPUT + p for p in emitted}):
        measure(path, files, generated, meter)
    require({k for k, v in files.items() if v["kind"] == "generatedLean"} == set(native),
            "unreviewed generated files")
    for path, unit in native.items():
        require(files[path]["sha256"] == unit["sha256"], "changed native file")
    for path, digest in {**inputs, **driver_sources.PINS}.items():
        require(files[path]["sha256"] == digest, "changed support")
    queries = requests(files, generated)
    parsed = headers(queries, app["parse"])
    graph, records = reconcile(files, parsed, generated, emitted)
    graph.update(py)
    for path, unit in native.items():
        graph[path].update(unit["files"])

    declared, expanded, shared = scoped(rows, graph, base["sharedRoots"], data, traversal["closure"])
    used = set.union(shared, *declared.values())
    charged = set.union(shared, *expanded.values())
    require(set(native) <= used and set(inputs) <= used and set(reviewed) <= charged, "unused sources")
    require(not hash_only & charged, "unexpected executable dependency")
    require(used <= charged <= files.keys(), "incomplete membership")
    omitted = files.keys() - charged - hash_only
    for path, info in files.items():
        measure(path, files, generated, meter)
        info.pop("imports")
        info.pop("inScope", None)
        info["declaredClosure"] = [k for k, g in declared.items() if path in g]
        info["expandedClosure"] = [k for k, g in expanded.items() if path in g]
        info["sharedClosure"] = path in shared
    source_set = count.digest(count.canonical({p: f["sha256"] for p, f in files.items()}))
    review = set(reviewed)
    hashes = {p: count.digest((HERE / p).read_bytes()) for p in (
        "Headers.lean", "bindings.py", "count.py", "spans.py", "driver_sources.py",
        "translations.py", "translations.json", "closure.py")}
    return dict(schema="theseus.application-closure/1", reviewedMap=base["reviewedMap"],
                sourceSet=source_set, baseSet=SOURCE_SET, readers=hashes,
                origins=native, sources=files, python=py_sites, headers=records,
                external=base["unresolved"]["external"], unpriced=base["unpricedInputs"],
                omitted=sorted(omitted), hashOnly=sorted(hash_only),
                hashPrice=count.totals(files, hash_only)["python"],
                declared=summary(files, declared, review, data),
                expanded=summary(files, expanded, review, data),
                shared=accounting(files, shared, review, data),
                all=accounting(files, charged, review, data),
                acceptance=False, builds=0, fullAttribution=None)


def brief(r):
    return dict(sourceSet=r["sourceSet"], all=r["all"]["whole"],
                unclassifiedLean=r["all"]["unclassifiedLean"],
                overlay=r["all"]["overlay"], hashOnly=r["hashPrice"], omitted=r["omitted"],
                headers=len(r["headers"]), imports=sum(map(len, r["headers"].values())),
                declared={k: {name: v["tokens"] for name, v in s["whole"].items()}
                          for k, s in r["declared"]["tasks"].items()},
                acceptance=False, fullAttribution=None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    parser.add_argument("--details", action="store_true")
    parser.add_argument("--source-set")
    args = parser.parse_args()
    r = report(args.generated.resolve(strict=True))
    if args.source_set:
        require(r["sourceSet"] == args.source_set, "source set drift")
    sys.stdout.buffer.write(count.canonical(r if args.details else brief(r)))


if __name__ == "__main__":
    main()
