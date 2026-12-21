"""Static six-client comparison of the public Phase 8 substitution row."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
METER = "scripts/framework_measure.py"
PRICE = "verification/deterministic/applications/costs/spans.py"
PLAN = "verification/deterministic/matrix/plan.json"
MODEL = (HERE / "charges.py").relative_to(ROOT).as_posix()
ARMS = ["direct", "manual-realization", "checked-match"]
CASES = {"A": ("AccumulatorLink", "clientStepA", "clientRefuseA", 4),
         "D": ("AccumulatorAlternativeLink", "clientStepAlternative", "clientRefuseAlternative", 5),
         "C": ("EqualLink", "equalStep", "equalRefuse", 4)}
ROUTE = {"direct": {"operation", "construction"},
         "manual-realization": {"representation", "effects", "realization-laws", "contract-implications",
                                "publication", "lifetime", "cleanup"},
         "checked-match": {"reselection"}}
COMMON = {"setup", "client", "public", "link", "witness", "adequacy", "outcome"}
EXTRA = {"controls", "standalone", "audit", "unused", "comparison"}
SOURCE = {k: "examples/deterministic/" + p for k, p in
          dict(A="a/accumulator.hpp", D="alternative/accumulator.hpp", step="step.cpp",
               refuse="refuse.cpp", header="accumulation.hpp", included="count.hpp").items()}
SOURCE["C"] = "tests/framework/pair/equal/accumulator.hpp"
SUPPORT = ["Theseus/Header.lean", "tests/framework/KernelDeps.lean"] + [
    f"Theseus/Framework/{m}.lean" for m in
    "GuardedMode GuardedMethod Construct SelectionMode Select Occurrence".split()]


def source(module):
    directory = ("pair/" if module.startswith("Equal") else "" if
                 module in ("AccumulatorPublic", "Accumulator") else "clients/")
    return f"tests/framework/{directory}{module}.lean"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


def load():
    pins = {}
    for line in (HERE / "inputs.sha256").read_text().splitlines():
        value, path = line.split("  ")
        f = ROOT / path
        require(path not in pins and f.resolve(strict=True) == f and digest(f) == value, "stale " + path)
        pins[path] = value
    require(pins[METER] == "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33"
            and pins[PRICE] == "4e34a192a05da105393b55ccd040562e139adb70a1a338c719abfd7f1667ace4",
            "lexical policy")
    cfg = runpy.run_path(str(ROOT / MODEL))
    blocks = cfg["BLOCKS"]
    expected = {METER, PRICE, PLAN, MODEL, *map(source, blocks), *SOURCE.values(), *SUPPORT}
    require(pins.keys() == expected, "inventory mismatch")
    text = {m: (ROOT / source(m)).read_text() for m in blocks}
    row, = (r for r in json.loads((ROOT / PLAN).read_text())["rows"] if r["id"] == "substitution")
    audit(text, row)
    return pins, blocks, cfg["CATEGORIES"], text, runpy.run_path(str(ROOT / METER)), runpy.run_path(str(ROOT / PRICE))


def audit(text, row):
    require(row["charge"] == ["contract-implications", "realization-laws", "reselection"]
            and row["replay"] == ["provider", "client", "link", "adequacy", "witness"], "matrix charge")
    require(row["phase"] == 8 and row["arms"] == ARMS and row["applications"] == ["api-a", "candidate"]
            and row["controls"] == ["proof:stronger-pre", "proof:weaker-post",
                                    "proof:cost-drift", "selection:stale-body"], "matrix")
    for module, step, refuse, cost in CASES.values():
        for kind, program, result, calls in [("step", step, 4, 2), ("refuse", refuse, 10, 3)]:
            flat = " ".join(text[module].split())
            require(f"theorem {kind}Complete : Complete Pair.{program} {result} {1+cost+calls} :=" in flat
                    and f"theorem {kind}Safe : NormalResult Pair.{program} {result}" in flat
                    and f"def {kind}Lifetime : Lifetime Pair.{program} " in flat
                    and f" {cost} := lifetime {kind}Construct rfl" in flat, "charge " + module)
            wit = text["EqualWitness" if module == "EqualLink" else "AccumulatorWitness"]
            require(f"OutcomeOf Pair.{program} (.normal {result})" in wit, "witness " + program)
    for mod, needles in {
        "EqualResults": ["theorem stronger", "theorem weaker", "theorem costDrift", "theorem stale",
                         "theorem moved", "theorem incompatible", "theorem outcomes", "theorem charges"],
        "EqualProvider": ["theorem accepts", "theorem reflects", "imod step", "field.decrease"],
        "EqualLink": ["apply initialized", "Equal.spec oneChecked.link", "Equal.spec twoChecked.link"],
        "EqualBindings": ["one.main.fn = stepA.main.fn", "two.main.fn = refuseA.main.fn"],
        "EqualAudit": ["checkPass env [``step]", "checkPass env [``refuse]", "``Single.leave"],
    }.items():
        require(all(n in text[mod] for n in needles), "missing root " + mod)


def owners(mask):
    suffix = mask[-1] if mask.endswith(("1", "2")) else ""
    who = mask.removesuffix(suffix)
    require(who in {"*", "A", "D", "C", "AC", "AD", "X"} and (not suffix or who in "*ADC"), "scope")
    return tuple(p + i for p in CASES if who == "*" or p in who for i in (suffix or "12"))


def partition(blocks, categories, text, meter):
    data, ranges = {}, []
    for module, codes in blocks.items():
        path = source(module)
        lines = meter["strip_comments"](text[module], ".lean").split("\n")
        n = len(text[module].splitlines())
        lo = 1
        for block in codes.split():
            stop, mask, cat, role = block.split(":")
            hi, tasks = int(stop), owners(mask)
            require(lo <= hi <= n and cat in categories, "line range " + module)
            require(role in (set.union(COMMON, *ROUTE.values()) if tasks else EXTRA), "role " + role)
            for i in range(lo, hi+1):
                data[path, i] = categories[cat], tasks, (role,), len(meter["WORD"].findall(lines[i-1]))
            ranges.append((path, lo, hi, categories[cat], tasks))
            lo = hi+1
        require(lo == n+1, "unpriced tail " + module)
    return data, ranges


def closure(text, start):
    pending, reached = [start], set()
    while pending:
        mod = pending.pop()
        if mod in reached or mod not in text:
            continue
        reached.add(mod)
        pending.extend(re.findall(r"^import (\w+)$", text[mod], re.M))
    return reached


def report(inputs):
    pins, blocks, cats, text, meter, price = inputs
    data, ranges = partition(blocks, cats, text, meter)
    names = owners("*")
    selected = {t: {k for k, (_, who, _, _) in data.items() if t in who} for t in names}
    by_provider = {k: selected[k+"1"] | selected[k+"2"] for k in CASES}
    roles = {r: {k for k, (_, _, tags, _) in data.items() if r in tags}
             for r in set.union(COMMON, EXTRA, *ROUTE.values())}
    total = set(data)
    active = set.union(*selected.values())
    subtotal = lambda keys: price["price"](data, keys)
    # Independent project line unions including the entire reviewed file sensitivity.
    groups = {**selected, **by_provider, "active": active, "whole": total}
    entries = []
    for key, keys in groups.items():
        costs = [dict(path=path, lines=[lo, hi], category=price["CORE"][cat])
                 for path, lo, hi, cat, _ in ranges if (path, lo) in keys and cat in price["CORE"]]
        entries.append(dict(id=key, corpus="comparison", family="substitution", capability="substitution",
                            kind="link", cost=costs))
    projected = meter["effort"](dict(baseline="source only", shared=[], files=pins, tasks=entries), ROOT)
    for label, keys in groups.items():
        require(projected["tasks"][label] == {price["CORE"].get(k, k): v for k, v in subtotal(keys).items()
                if k in price["CORE"] or k in ("mechanical", "authored")}, "project union " + label)

    def stats(keys):
        return {k: v for k, v in subtotal(keys).items() if k in ("mechanical", "authored", "total")}

    def inventory(p):
        raw = (ROOT / p).read_text()
        return dict(lines=len(raw.splitlines()), tokens=len(meter["WORD"].findall(
                    meter["strip_comments"](raw, Path(p).suffix))))

    def full_imports(root):
        mods = closure(text, root)
        return dict(modules=sorted(mods), cost=stats(set.union(*(modules[m] for m in mods))))

    def detail(p, keys):
        a, b = selected[p+"1"], selected[p+"2"]
        require(all(keys & roles[r] for r in ("link", "operation", "construction", "publication",
                "lifetime", "cleanup", "adequacy", "witness", "outcome", "reselection")), "coverage")
        require(all((a & roles[k]) and (b & roles[k]) for k in ("witness", "outcome", "link")),
                "caller role")
        return dict(wholeLink=full_imports(CASES[p][0]),
                    wholeOutcome=full_imports("EqualResults" if p == "C" else "AccumulatorResults"),
                    constructor=CASES[p][-1], equalCost=CASES[p][-1] == 4,
                    cost=subtotal(keys), step=stats(a), refuse=stats(b),
                    extraStep=stats(a-b), extraRefuse=stats(b-a),
                    layers={**{r: stats(keys & set.union(*(roles[s] for s in bucket)))
                               for r, bucket in ROUTE.items()},
                            "other": stats(keys & set.union(*(roles[s] for s in COMMON)))},
                    roles={r: stats(keys & group) for r, group in sorted(roles.items()) if keys & group})

    modules = {m: {k for k in total if k[0] == source(m)} for m in blocks}
    return dict(schema="substitution-cost/1", acceptance=False, independentRouteCosts=None,
                scopes={p: detail(p, keys) for p, keys in by_provider.items()},
                matched=subtotal(by_provider["A"] | by_provider["C"]),
                retained=subtotal(set.intersection(*by_provider.values())), active=subtotal(active),
                extra={r: stats(roles[r]) for r in sorted(EXTRA)}, whole=subtotal(total),
                wholeByFile={m: stats(keys) for m, keys in modules.items()},
                providers={order: {k: {b: n for b, n in item.items() if b in ("mechanical","authored","total")}
                    for k, item in price["incremental"](data, by_provider, order).items()}
                    for order in ("ADC","ACD","CDA","DCA")},
                cpp={k: inventory(p) for k, p in SOURCE.items()}, support={p: inventory(p) for p in SUPPORT})


if __name__ == "__main__":
    print(json.dumps(report(load()), indent=2, sort_keys=True))
