"""Measure reviewed source intervals. No proof, build or timing credit."""
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
METER = ROOT / "scripts/framework_measure.py"
POLICY = ROOT / "verification/cost-policy.json"
REVIEW = {
    "invoke": "b5f71a56e7c1f49ce1dfc994e6dd3f90d71c4fad51539005aab09a86a76b27a3",
    "other": "a9498ad3965885de12062afeb696bfc6e53bc906a46f4dc42da1c77bbb08c914",
}
METER_PIN = "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33"
POLICY_PIN = "32d85325b63bddb682378a260567196cdc9e0b21f119243b250fcc3d957f8264"
ROLES = {"body", "client", "link", "witness", "control"}
SCOPES = {"direct", "support", "gate", "runner", "comparison", "imported", "engine", "native"}
OTHER = {"audit", "setup"}
CORE = dict(specification="spec", domain="lemma", model="model", representation="representation",
            invariant="invariant", proof="proof", hint="hint", adapter="adapter", generated="generated")


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load():
    require(digest(METER) == METER_PIN and digest(POLICY) == POLICY_PIN, "meter or policy changed")
    source = HERE.parent / "check.py"
    require(digest(source) == "8a6e0f64c1d61431093bf57b01ee1a6c4064110cbc9d332cfe4f57503c368695",
            "changed source reader")
    public = runpy.run_path(str(source))
    book = public["parse"](public["DATA"].read_bytes())
    anchors = public["check"](book)
    maps = {}
    for family, pin in REVIEW.items():
        file = HERE / (family + "_spans.json")
        require(digest(file) == pin, "unreviewed assignment " + family)
        maps[family] = public["parse"](file.read_bytes())
    return book["rows"], anchors, maps, runpy.run_path(str(METER))


def expand(rows, maps, meter):
    ids = [r["id"] for r in rows]
    files, data = {}, {}
    for group, review in maps.items():
        tasks = [r["id"] for r in rows if bool(r["job"]) == (group == "invoke")]
        require(set(review) == {"tasks", "files"} and review["tasks"] == tasks, "task order")
        for rel, item in review["files"].items():
            file = ROOT / rel
            require(rel not in files and rel.endswith(".lean") and file.resolve().is_relative_to(ROOT)
                    and file.resolve().relative_to(ROOT).as_posix() == rel, "duplicate or indirect path")
            require(set(item) == {"sha256", "rows"} and item["sha256"] == digest(file), "source pin " + rel)
            files[rel] = item["sha256"]
            text = file.read_text()
            clean = meter["strip_comments"](text, ".lean").split("\n")
            n = len(text.splitlines())
            start = 1
            for lo, hi, cat, owners, tags in item["rows"]:
                require(type(lo) is type(hi) is int and lo == start and lo <= hi <= n, "partition " + rel)
                require(cat in CORE or cat in OTHER, "primary category " + rel)
                require(type(owners) is list and owners and len(set(owners)) == len(owners)
                        and set(owners) <= set(tasks), "span ownership " + rel)
                require(type(tags) is list and all(re.fullmatch("[a-z0-9-]+", t) for t in tags)
                        and "lean" in tags and len(set(tags)) == len(tags) and ROLES.intersection(tags)
                        and len(SCOPES.intersection(tags)) == 1
                        and len({"historic", "development"}.intersection(tags)) == 1, "span tags " + rel)
                require((cat == "generated") == ("native" in tags), "generated category " + rel)
                for i in range(lo, hi+1):
                    data[rel, i] = cat, tuple(owners), tuple(tags), len(meter["WORD"].findall(clean[i-1]))
                start = hi + 1
            require(n and start == n + 1, "uncovered lines " + rel)
    require({t for _, owners, _, _ in data.values() for t in owners} == set(ids), "absent task")
    return files, data


def coverage(anchors, data):
    direct = defaultdict(set)
    for task, refs in anchors.items():
        for ref, line in refs.items():
            rel = ref.split("#")[0]
            require((rel, line) in data and task in data[rel, line][1], "missed anchor " + ref)
            direct[rel].add(task)
    for row in json.loads(POLICY.read_bytes())["files"]["search.body"]:
        rel = row["path"]
        count = len((ROOT / rel).read_text().splitlines())
        a, b = row.get("lines", [1, count])
        for i in range(a, b+1):
            require(data[rel, i][0] == row["category"] and "search" in data[rel, i][1], "search side charge")
    return direct


def price(data, selection):
    lines, tokens = Counter(), Counter()
    for key in selection:
        cat, _, _, n = data[key]
        groups = ["total", cat]
        if cat != "generated":
            groups.append("handwritten")
            if cat not in OTHER:
                groups.append("authored")
        if cat in ("proof", "adapter", "hint"):
            groups.append("mechanical")
        for label in groups:
            lines[label] += 1
            tokens[label] += n
    return {k: dict(lines=lines[k], tokens=tokens[k]) for k in sorted(lines)}


def incremental(data, by_task, order):
    """Marginal source intervals in a fixed order. No runtime model."""
    seen, costs = set(), {}
    for key in order:
        costs[key] = price(data, by_task[key] - seen)
        seen.update(by_task[key])
    return costs


def native(rows, meter):
    files, users = {}, {}
    for row in rows:
        support = [s for s in row["support"] if s.endswith((".cpp", ".hpp"))]
        names = sorted(set([row["source"], *row["headers"], *row["clients"], *support]))
        users[row["id"]] = names
        for name in names:
            if name in files:
                continue
            path = ROOT / name
            text = path.read_text()
            clean = meter["strip_comments"](text, path.suffix)
            files[name] = dict(lines=len(text.splitlines()), tokens=len(meter["WORD"].findall(clean)))
    def counts(names):
        return {field: sum(files[name][field] for name in names) for field in ("lines", "tokens")}
    return dict(combined=counts(files), files=files, tasks={k: counts(v) for k, v in users.items()})


def reconcile(meter, files, maps, by_task, combined):
    # Independently pass the original intervals to the project union meter.
    # Keep setup and audit separate from its eight authored categories.
    units = [dict(id=task, family=task, capability=task, corpus="comparison", kind="public",
                  cost=[dict(path=rel, category=CORE[cat], lines=[a, b])
                        for review in maps.values() for rel, item in review["files"].items()
                        for a, b, cat, owners, _ in item["rows"] if task in owners and cat in CORE])
             for task in by_task]
    bill = meter["effort"](dict(baseline="public intervals", tasks=units, shared=[], files=files), ROOT)
    def project(totals):
        return {CORE.get(k, k): v for k, v in totals.items() if k in CORE or k in ("mechanical", "authored")}
    require(bill["combined"] == project(combined), "aggregate meter mismatch")
    require(bill["tasks"] == {k: project(v) for k, v in by_task.items()}, "task meter mismatch")


def report(rows, anchors, maps, meter):
    files, data = expand(rows, maps, meter)
    direct = coverage(anchors, data)
    by_task, tags = defaultdict(set), defaultdict(set)
    for key, (_, owners, labels, _) in data.items():
        for owner in owners:
            by_task[owner].add(key)
        for tag in labels:
            tags[tag].add(key)
    tasks = {row["id"]: price(data, by_task[row["id"]]) for row in rows}
    total = price(data, data)
    reconcile(meter, files, maps, tasks, total)
    evidence = {k for k in data if k[0] in direct}
    def sub(scope):
        return dict(union=price(data, scope), byRole={r: price(data, scope & tags[r]) for r in sorted(ROLES)})
    return dict(schema="theseus.public-spans/1", sourceOnly=True, acceptance=False, fullCost=None,
                reviews=REVIEW, files=len(files), directFiles=len(direct), anchors=sum(map(len, anchors.values())),
                spans=sum(len(x["rows"]) for v in maps.values() for x in v["files"].values()),
                combined=total, evidenceFiles=price(data, evidence), native=native(rows, meter),
                marginal=dict(forward=incremental(data, by_task, tasks),
                              backward=incremental(data, by_task, reversed(tasks))),
                tags={t: price(data, keys) for t, keys in sorted(tags.items())},
                tasks={task: dict(**sub(keys), attributedEvidence=price(data, keys & evidence),
                                  evidenceFiles=price(data, {k for k in evidence if task in direct[k[0]]}),
                                  exclusive=price(data, {k for k in keys if len(data[k][1]) == 1}))
                       for task, keys in ((t, by_task[t]) for t in tasks)})


if __name__ == "__main__":
    print(json.dumps(report(*load()), indent=2, sort_keys=True))
