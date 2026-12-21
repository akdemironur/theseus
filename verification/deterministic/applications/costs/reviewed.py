"""Read the five line ledgers directly, without executing their study readers."""
import ast
import json
from pathlib import Path
import re

import attribute as a


def reviewed(graph):
    """Use an authenticated closure graph. Only sources in the expanded union get claims.

    Activity is local to the original study. External translations have no line
    ledger here. The declaration inventory alone tolerates changed sources,
    recording and excluding them before looking at any line numbers.
    """
    require = a.require
    views = a.D + "view-cost/"
    pair = a.D + "pair/substitution-cost/"
    walk = a.D + "traversals/"
    costs = a.D + "applications/costs/"
    tests = "tests/framework/"
    records = {p: row for p, row in graph["sources"].items()
               if p.endswith(".lean") and (row["sharedClosure"] or row["expandedClosure"])}
    claims, rejected, active = {}, {}, {}
    limits = {}
    categories = dict(S="setup", C="specification", R="representation", M="model",
                      I="invariant", L="domain", P="proof", T="adapter", H="hint", Z="audit")

    def read(path, digest):
        rel = Path(path)
        require(not rel.is_absolute() and rel.as_posix() == path and ".." not in rel.parts,
                "noncanonical ledger input " + path)
        src = a.ROOT / rel
        require(src.is_file() and src.resolve() == src, "indirect ledger input " + path)
        return a.checked(src, digest)

    def unique(items):
        result = dict(items)
        require(len(result) == len(items), "duplicate table key")
        return result

    def literal(raw, name):
        node, = [s.value for s in ast.parse(raw).body if isinstance(s, ast.Assign)
                 and len(s.targets) == 1 and isinstance(s.targets[0], ast.Name)
                 and s.targets[0].id == name]
        require(isinstance(node, ast.Dict), "expected literal map " + name)
        return unique([(ast.literal_eval(k), ast.literal_eval(v))
                       for k, v in zip(node.keys, node.values, strict=True)])

    trusted = {p: read(p, sha) for p, sha in a.TRUST.items()}

    def manifest(base):
        rows = trusted[base + "inputs.sha256"].decode().splitlines()
        pins = unique([(p, sha) for sha, p in (line.split("  ") for line in rows)])
        for p, sha in pins.items():
            read(p, sha)
        return pins

    v, b, t = manifest(views), manifest(pair), manifest(walk)

    def size(path, digest):
        n = len(read(path, digest).decode().splitlines())
        if path in records:
            row = records[path]
            require((row["sha256"], row["lines"]) == (digest, n), "graph conflict " + path)
        return n

    def add(path, first, last, source, label, enabled=None):
        if path not in records or path.startswith("generated/"):
            return
        require(type(first) is type(last) is int and 1 <= first <= last <= records[path]["lines"],
                "outside source " + path)
        cat = {"spec": "specification", "lemma": "domain"}.get(label, label)
        require(cat == "generated" or cat in categories.values(), "unexpected category " + cat)
        for i in range(first, last + 1):
            key = path, i
            prior = claims.setdefault(key, {})
            # An inventory declaration may be charged to several tasks.
            require(source not in prior or (source == "inventory" and prior[source] == cat),
                    f"overlapping claims {source} {path} {i}")
            prior[source] = cat
            if enabled is not None:
                active.setdefault(key, {})[source] = enabled

    def through(path, source, last, label, enabled=None, first=None):
        start = limits.get((path, source), 0) + 1
        require((first is None or type(first) is int and first == start)
                and type(last) is int and last >= start, "nonconsecutive interval " + path)
        add(path, start, last, source, label, enabled)
        limits[path, source] = last

    def complete(path, source, digest):
        require(limits.get((path, source)) == size(path, digest), "uncovered source " + path)

    # Both independent upstream manifests pin the file containing the review digests.
    policy = costs + "spans.py"
    require(v[policy] == b[policy], "review policy conflict")
    maps = literal(read(policy, b[policy]), "REVIEW")
    require(set(maps) == {"invoke", "other"}, "review inventory")
    seen = set()
    for stem, sha in maps.items():
        review = json.loads(read(costs + stem + "_spans.json", sha), object_pairs_hook=unique)
        for p, item in review["files"].items():
            require(p in records and p not in seen and not p.startswith("generated/"),
                    "absent or repeated review " + p)
            seen.add(p)
            for lo, hi, label, owners, _ in item["rows"]:
                require(owners and set(owners) <= set(review["tasks"]), "review owners " + p)
                through(p, "review", hi, label, first=lo)
            complete(p, "review", item["sha256"])

    table = views + "sites.json"
    for family, sites in json.loads(read(table, v[table]), object_pairs_hook=unique).items():
        arms = {"Queue": "hbwg", "Unique": "hbg"}[family]
        for mod, cells in sites.items():
            p = (tests + "views/" + mod[1:] if mod.startswith("@")
                 else "Theseus/Library/" + family + "/" + mod) + ".lean"
            for cell in cells.split():
                end, mask, code, _ = cell.split(":")
                require(mask in ("*", "x") or mask and mask == "".join(c for c in arms if c in mask),
                        "view mask " + mask)
                through(p, "views", int(end), categories[code], mask != "x")
            complete(p, "views", v[p])

    table = pair + "charges.py"
    require(b[table] == v[table], "pair table conflict")
    for mod, cells in literal(read(table, b[table]), "BLOCKS").items():
        folder = ("pair/" if mod.startswith("Equal") else
                  "" if mod in {"Accumulator", "AccumulatorPublic"} else "clients/")
        p = tests + folder + mod + ".lean"
        for cell in cells.split():
            end, mask, code, _ = cell.split(":")
            require(re.fullmatch(r"X|AC|AD|[*ACD][12]?", mask), "pair mask " + mask)
            # All masks except X designate at least one of A, D, C and a caller.
            through(p, "pair", int(end), categories[code], mask != "X")
        complete(p, "pair", b[p])

    table = walk + "ranges.tsv"
    header, *rows = read(table, t[table]).decode().splitlines()
    require(header.split("\t") == ["file", "end", "category", "operations", "arms", "component"],
            "traversal columns")
    for row in rows:
        mod, end, label, ops, arm, _ = row.split("\t")
        p = tests + mod + ".lean"
        require(p in t and (ops == "-") == (arm == "-"), "traversal input " + p)
        through(p, "walk", int(end), label, arm != "-")
    for p in t:
        if p.startswith(tests) and p.endswith(".lean"):
            complete(p, "walk", t[p])

    book = json.loads(trusted[a.INVENTORY], object_pairs_hook=unique)
    checked_inventory = set()
    for task in book["tasks"]:
        for item in task["cost"]:
            p = item["path"]
            if p not in records:
                continue
            expected, current = book["files"][p], records[p]["sha256"]
            if not p.startswith("generated/") and p not in checked_inventory:
                size(p, current)
                checked_inventory.add(p)
            if expected != current:
                rejected[p] = [expected, current]
                continue
            lo, hi = item["lines"]
            add(p, lo, hi, "inventory", item["category"])
    shared = set()
    for item in book["shared"]:
        p = item["path"]
        if p not in records:
            continue
        n = size(p, book["files"][p])
        first, last = item.get("lines", (1, n))
        require(item["category"] == "shared" and 1 <= first <= last <= n, "invalid shared range")
        shared.update((p, i) for i in range(first, last + 1))
    return claims, rejected, active, shared
