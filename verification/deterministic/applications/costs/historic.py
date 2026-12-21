"""Assign primary costs to the exact historic shared mask in the application graph."""
from argparse import ArgumentParser
from collections import defaultdict
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from bindings import ROOT, count, require
import attribute as a
import spans
import support

LEDGER = HERE / "historic.json"
PIN = "e856398893e00844491f39fb76b648c429533313c911e5c5c18dd089cca27778"
MASK = "60118449551cf3b9f02ee2d037e3fb3debf1bc971fdbcd5cbf09f5f00e14056d"


def read_ledger():
    raw = a.checked(LEDGER, PIN)
    table = json.loads(raw)
    require(raw == (json.dumps(table, indent=2, sort_keys=True) + "\n").encode(), "historic ledger encoding")
    return table


def residual(categories, prior):
    """The earlier supplement covers whole files only. Preserve gaps here."""
    return {(p, i): historic for p, rows in categories["files"].items() if p not in prior["files"]
            for begin, end, _, state, _, _, historic in rows if state == "unknown"
            for i in range(begin, end + 1)}


def expand(graph, ledger, allowed):
    meter = count.readers()[2]
    data, files = {}, {}
    for p, segments in ledger.items():
        info = graph["sources"][p]
        require(info["kind"] == "unmarkedLean", "wrong kind " + p)
        words = a.line_tokens(a.checked(ROOT / p, info["sha256"]), meter)
        require((len(words), sum(words)) == (info["lines"], info["tokens"]), "price " + p)
        jobs = info["expandedClosure"]
        keys, rows, last = set(), [], 0
        for part in segments.split():
            parsed = re.fullmatch(r"([1-9][0-9]*)-([1-9][0-9]*):([a-z])", part)
            require(parsed and parsed[3] in support.CATEGORIES, "invalid interval " + p)
            start, end = int(parsed[1]), int(parsed[2])
            role = support.CATEGORIES[parsed[3]]
            require(last < start <= end <= len(words), "overlap or bounds " + p)
            last = end
            rows.append([start, end, role, sum(words[start-1:end])])
            for i in range(start, end + 1):
                key = p, i
                require(key in allowed, "outside reviewed mask " + p)
                data[key] = role, tuple(jobs), ("lean", "historicShared"), words[i-1]
                keys.add(key)
        require(keys, "empty mapping " + p)
        files[p] = dict(intervals=rows, price=spans.price(data, keys), sha256=info["sha256"], tasks=jobs)
    require(data.keys() == allowed, "incomplete mask")
    return data, files


def layer(graph, categories, prior, ledger):
    unknown = residual(categories, prior)
    selected = {k for k, old in unknown.items() if old}
    data, files = expand(graph, ledger, selected)
    mask = [[p, i, data[p, i][3]] for p, i in sorted(data)]
    require(count.digest(count.canonical(mask)) == MASK, "unexpected historical lines")
    require(ledger == read_ledger(), "historic category substitution")
    order = prior["order"]
    groups, jobs = defaultdict(set), {job: set() for job in order}
    for k, (_, uses, _, _) in data.items():
        require(uses, "unreached line")
        for job in uses:
            jobs[job].add(k)
        groups["frequency-" + str(len(uses))].add(k)
        groups[str(Path(k[0]).parent)].add(k)
    price = spans.price(data, selected)
    require(dict(files=len(files), **price["total"]) == categories["historicShared"], "historic total")
    keep = set(unknown) - selected
    rest = dict(files=len({p for p, _ in keep}), **{
        u: prior["retainedUnknown"][u] - price["total"][u] for u in ("lines", "tokens")})
    require(rest["lines"] == len(keep) and rest["tokens"] >= 0, "remaining mask")
    billed = prior["pricedUnion"]
    union = {role: {u: billed.get(role, {}).get(u, 0) + price.get(role, {}).get(u, 0)
                    for u in ("lines", "tokens")} for role in set(billed) | set(price)}
    for u in ("lines", "tokens"):
        leftover = sum(categories["totals"][k][u] for k in ("disputed", "traversal", "declaration"))
        require(union["handwritten"][u] + rest[u] + leftover ==
                graph["all"]["whole"]["unmarkedLean"][u], "source conservation")
    return dict(schema="theseus.historic-cost/1", graph=categories["closure"], ledger=PIN, mask=MASK,
                support=count.digest(count.canonical(prior)), inventory=a.TRUST[a.INVENTORY],
                historyChecked=prior["historyChecked"], files=files, historic=price, pricedUnion=union,
                groups={k: spans.price(data, v) for k, v in groups.items()}, retainedUnknown=rest,
                order=order, byTask={k: spans.price(data, v) for k, v in jobs.items()},
                forward=spans.incremental(data, jobs, order), backward=spans.incremental(data, jobs, reversed(order)),
                sharedDeduction=0, fullAttribution=None, acceptance=False)


def report(graph, categories, prior, verify_history):
    want = support.report(graph, categories, support.read_ledger(), verify_history)
    require(count.canonical(want) == count.canonical(prior), "different support ledger")
    return layer(graph, categories, prior, read_ledger())


def read(path):
    raw = path.read_bytes()
    value = json.loads(raw)
    require(raw == count.canonical(value), "noncanonical report " + path.name)
    return value


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    for name in ("graph", "categories", "support"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--check-history", action="store_true")
    args = cli.parse_args()
    cost = report(a.read_graph(args.graph), read(args.categories), read(args.support), args.check_history)
    sys.stdout.buffer.write(count.canonical(cost))
