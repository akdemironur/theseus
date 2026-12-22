"""One primary category per line of the eleven public Lean import closures."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import historic
from bindings import ROOT, count, require
import spans

BOOK = HERE / "retained.json"
PIN = "9209dfde8af231d7b206c3dbeb028ceef1954f9ed51b24f59b2cd5c73b7b7268"


def ledger():
    raw = historic.a.checked(BOOK, PIN)
    table = json.loads(raw)
    require(raw == (json.dumps(table, indent=2, sort_keys=True) + "\n").encode(), "noncanonical retained spans")
    return table


def scope(path):
    if path.startswith("tests/"):
        return "fixtures"
    if path.count("/") == 1:
        return "machine"
    return path.split("/")[1]


def summary(records, names):
    totals = defaultdict(Counter)
    for path in names:
        for key, amount in records[path]["price"].items():
            totals[key].update(amount)
    return dict(totals)


def scopes(graph, records, order, arm):
    membership = {p: graph["sources"][p][arm + "Closure"] for p in records}
    chosen = {t: {p for p, tasks in membership.items() if t in tasks} for t in order}
    sets = graph[arm]
    all_paths = set().union(*chosen.values())

    def totals(paths, expected):
        result = summary(records, paths)
        for key, kind in [("handwritten", "unmarkedLean"), ("generated", "generatedLean")]:
            require(result[key] == {u: expected[kind][u] for u in ("tokens", "lines")}, arm + " coverage")
        return result

    def marginal(walk):
        seen, result = set(), {}
        for task in walk:
            result[task] = summary(records, chosen[task] - seen)
            seen.update(chosen[task])
        return result

    return dict(union=totals(all_paths, sets["union"]["whole"]),
                byTask={t: totals(chosen[t], sets["tasks"][t]["whole"]) for t in order},
                forward=marginal(order), backward=marginal(reversed(order)))


def assign(graph, categories, prior, retained, table):
    # Keep old comparisons intact. Assignment here is a separate, complete-file view.
    remaining = {k for k, shared in historic.residual(categories, prior).items() if not shared}
    where = {p: row["kind"] for p, row in graph["sources"].items()
             if p.endswith(".lean") and row["expandedClosure"]}
    tasks = retained["order"]
    walks = {(p, i) for p, parts in categories["files"].items()
             for lo, hi, _, state, *_ in parts if state == "traversal" for i in range(lo, hi+1)}
    data, extra = historic.expand(graph, table, remaining | walks)
    require(table == ledger(), "retained category substitution")
    require(len(remaining) == retained["retainedUnknown"]["lines"] and
            sum(data[k][3] for k in remaining) == retained["retainedUnknown"]["tokens"], "different remainder")
    files, groups = {}, defaultdict(set)
    by_basis = defaultdict(list)
    for p, kind in where.items():
        meta = graph["sources"][p]
        if kind == "generatedLean":
            # Includes translations outside the checkout. Their whole-file
            # prices come from the pinned graph, with no synthetic line costs.
            total = dict(lines=meta["lines"], tokens=meta["tokens"])
            files[p] = dict(sha256=meta["sha256"], scope="generated", price=dict(generated=total, total=total),
                            intervals=[[1, meta["lines"], "generated", meta["tokens"], "generated"]])
            groups["generated"].add(p)
            continue
        require(kind == "unmarkedLean", "unexpected input kind " + p)
        intervals = []
        for start, end, n, state, options, _, shared in categories["files"][p]:
            if state in {"unknown", "traversal"}:
                continue
            if state == "assigned":
                role = options["review"]
            elif state == "extension":
                require(len(set(options.values())) == 1, "conflicting extension")
                role = next(iter(options.values()))
            elif state == "declaration":
                role = options["inventory"]
            else:
                require(state == "disputed" and not shared, "unhandled origin " + p)
                role = options["views"]
            intervals.append([start, end, role, n, state])
        for basis, book in [("support", prior["files"]), ("historic", retained["files"]), ("retained", extra)]:
            if p in book:
                intervals.extend([*row, basis] for row in book[p]["intervals"])
        intervals.sort()
        last = 0
        for i, j, role, n, basis in intervals:
            require(i == last+1 and i <= j and role in spans.CORE.keys() | spans.OTHER and role != "generated",
                    "gap, overlap or invalid label " + p)
            by_basis[basis].append((i, j, n, role))
            last = j
        require(last == meta["lines"], "incomplete file " + p)
        price = aggregate([(i, j, n, role) for i, j, role, n, _ in intervals])
        require(price["total"]["tokens"] == meta["tokens"], "token conservation " + p)
        layer = scope(p)
        groups[layer].add(p)
        files[p] = dict(sha256=meta["sha256"], scope=layer, price=price, intervals=intervals)
    links = {k: aggregate(v) for k, v in by_basis.items()}
    require(links["disputed"] == categories["alternatives"]["views"], "disagreement prices")
    require(links["declaration"] == categories["categories"]["declaration"], "declaration prices")
    require(links["historic"] == retained["historic"] and links["support"] == prior["supplemental"],
            "prior support prices")
    return dict(schema="theseus.lean-union/1", graph=categories["closure"], ledger=PIN,
                historic=count.digest(count.canonical(retained)), historyChecked=retained["historyChecked"],
                columns=["first", "last", "category", "tokens", "origin"], files=files,
                scope={k: summary(files, group) for k, group in groups.items()}, basis=links, order=tasks,
                previousWalk=categories["categories"]["traversal"], disputedInventory=categories["alternatives"]["inventory"],
                declared=scopes(graph, files, tasks, "declared"), expanded=scopes(graph, files, tasks, "expanded"),
                sharedDeduction=0, acceptance=False, matchedEffort=None)


def aggregate(rows):
    result = defaultdict(Counter)
    for i, j, n, role in rows:
        labels = ["total", "handwritten", role]
        if role not in spans.OTHER:
            labels.append("authored")
        if role in {"adapter", "proof", "hint"}:
            labels.append("mechanical")
        for key in labels:
            result[key].update(lines=j-i+1, tokens=n)
    return dict(result)


def report(graph, categories, prior, retained, history):
    expected = historic.report(graph, categories, prior, history)
    require(count.canonical(retained) == count.canonical(expected), "historical report differs")
    return assign(graph, categories, prior, retained, ledger())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in ("graph", "categories", "support", "historic"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--check-history", action="store_true")
    args = parser.parse_args()
    output = report(historic.a.read_graph(args.graph), historic.read(args.categories), historic.read(args.support),
                    historic.read(args.historic), args.check_history)
    sys.stdout.buffer.write(count.canonical(output))
