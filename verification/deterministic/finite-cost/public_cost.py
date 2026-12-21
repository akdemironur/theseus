"""PublicEntry versus the open stack, using the same positive source boundary.

No proof jobs, shared deduction or credit for a previously built object.
The projection is a separate generated input. Control and audit costs, deeper
imports and timing are outside both positiveWithSupport totals.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OPEN = "e3d7d39c0f4648bf6b0da91c59c457016721db1764116cae720e57f40d0abd5d"
BASE = "tests/framework/public-entry/"
# Inclusive ends, category codes as in check.py, and site names.
ADDED = {
    BASE + "StackOpen.lean": (
        "a13b074e75584eac47f3341118a4860585c774b8682d1f46ef69e5cb61a7ac62",
        "8:S:setup 9:H:limits 10:H:scope 12:C:caller 13:T:caller 15:S:setup"),
    BASE + "StackInstall.lean": (
        "e90053ee5deefbbfe74de1f810314cddd1eb5592479d393e5ff6d2b92fbb3f42",
        "8:S:setup 9:C:link 10:T:link 12:S:setup"),
    BASE + "ProjectStack.lean": (
        "38e901b0f4d8bf40632f9796c048ab00b9e8205ddb75905a5c8fa5eecca4b338",
        "3:S:setup 5:T:emitter"),
    "tests/framework/stack-entry/StackFinal.lean": (
        "1ab77c8f5a69d6d22548bc3bb7413108d5c725df73477d54062887262311ae27",
        "7:S:setup 8:C:outcome 9:T:outcome 11:S:setup"),
    "Theseus/Framework/PublicEntry.lean": (
        "78c6e391842df7c043b9a8ae4e47d8a084be8e86d5974997a3570c8cfc4b2043",
        "7:S:setup 11:C:entry 15:S:setup 16:C:unique 19:P:unique 22:C:begin 24:T:begin "
        "30:T:macro 39:T:projection 46:T:emitter 48:S:setup"),
}
COMMANDS = {
    "StackOpen": ("caller", "cpp_client finite using spec"),
    "StackInstall": ("link", "cpp_finite_link operations with caller entry body"),
    "StackFinal": ("outcome", "cpp_finite_outcome linked with BitStack.witness"),
    "ProjectStack": ("emitter", "Theseus.Framework.PublicEntry.emit BitStack.program `StackCase.body"),
}
REMOVED = ["OpenClient", "OpenLink", "OpenOutcome", "ProjectEntry", "ParametricClient"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    require(path.absolute() == path.resolve(strict=True) and path.is_file(), "indirect input " + str(path))
    return path.read_bytes()


def combine(*terms):
    return {cat: {unit: sum(sign * price.get(cat, {}).get(unit, 0) for sign, price in terms)
                  for unit in ("lines", "tokens")}
            for cat in set().union(*(price for _, price in terms))}


def additions(base, meter, prices):
    data, modules, pins, tasks = {}, {}, {}, []
    for path, (pin, sites) in ADDED.items():
        raw = read(ROOT / path)
        require(sha256(raw).hexdigest() == pin, "changed source " + path)
        pins[path] = pin
        clean = meter["strip_comments"](raw.decode(), ".lean")
        words = [len(meter["WORD"].findall(line)) for line in clean.splitlines()]
        require(len(words) == len(raw.splitlines()), "physical lines " + path)
        name = Path(path).stem
        start, rows, costs = 1, [], []
        for site in sites.split():
            end, code, role = site.split(":")
            end, cat = int(end), base["CATS"][code]
            require(start <= end <= len(words), "bad interval " + path)
            rows.append([start, end, cat, role, sum(words[start-1:end])])
            for i in range(start, end + 1):
                data[path, i] = cat, name, role, words[i-1]
            if cat in prices["CORE"]:
                costs.append(dict(path=path, lines=[start, end], category=prices["CORE"][cat]))
            start = end + 1
        require(start == len(words) + 1 and name not in modules, "module coverage " + path)
        if name in COMMANDS:
            role, command = COMMANDS[name]
            sites = [i for i, line in enumerate(clean.splitlines(), 1)
                     if line.strip().startswith(("cpp_", "Theseus.Framework.PublicEntry.emit "))]
            require(len(sites) == 1 and clean.splitlines()[sites[0] - 1].strip() == command,
                    "invocation " + name)
            require(data[path, sites[0]][:3] == ("adapter", name, role), "unpriced invocation " + name)
        tasks.append(dict(id=name, corpus="comparison", family="stack", kind="module",
                          capability="automatic", cost=costs))
        modules[name] = dict(path=path, sha256=pin, intervals=rows,
                             price=prices["price"](data, [k for k in data if k[0] == path]))
    require(set(modules) == set(COMMANDS) | {"PublicEntry"}, "missing positive source")
    total = prices["price"](data, data)
    checked = meter["effort"](dict(files=pins, tasks=tasks, baseline="development", shared=[]), ROOT)
    for name, billed in {**checked["tasks"], "union": checked["combined"]}.items():
        price = total if name == "union" else modules[name]["price"]
        core = prices["CORE"]
        require(billed == {core.get(k, k): v for k, v in price.items()
                           if k in core or k in ("mechanical", "authored")}, "meter " + name)
    return modules, total


def report(translations, entry, body):
    reader = HERE / "open.py"
    require(sha256(read(reader)).hexdigest() == OPEN, "changed open reader")
    earlier = runpy.run_path(str(reader))
    old = earlier["report"](translations, entry)
    base = runpy.run_path(str(HERE / "check.py"))
    meter = runpy.run_path(str(ROOT / base["METER"]))
    prices = runpy.run_path(str(ROOT / base["PRICES"]))
    before, after = read(entry), read(body)
    marker = b"def BitStack.entryBody : Theseus.Stmt :=\n"
    require(sha256(before).hexdigest() == old["projection"]["sha256"] and before.count(marker) == 1
            and after == before.replace(marker, marker.replace(b"BitStack.entryBody", b"StackCase.body")),
            "projection differs beyond the declaration name")

    def generated(raw):
        clean = meter["strip_comments"](raw.decode(), ".lean")
        return dict(sha256=sha256(raw).hexdigest(), bytes=len(raw), lines=len(raw.splitlines()),
                    tokens=len(meter["WORD"].findall(clean)))

    added, new_cost = additions(base, meter, prices)
    reused = ["OpenModel", "OpenProvider", "OpenWitness", "EntryLink", *base["FINITE"], "FiniteOutcome"]
    previous = earlier["POSITIVE"] + earlier["ADAPTERS"] + base["FINITE"] + ["FiniteOutcome"]
    require(sorted(previous) == sorted(reused + REMOVED) and
            len(set(previous) | set(added)) == len(previous) + len(added), "overlapping scope")
    original = old["positiveWithSupport"]
    common = combine(*((1, old["modules"][m]) for m in reused))
    removed = combine(*((1, old["modules"][m]) for m in REMOVED))
    require(combine((1, common), (1, removed)) == original, "open union")
    current = combine((1, common), (1, new_cost))
    return dict(schema="theseus.public-stack-cost/1", sourceOnly=True, acceptance=False,
                openReader=OPEN, openInventory=old["inventory"], sharedDeduction=0,
                projection=dict(OpenEntry=generated(before), StackBody=generated(after)),
                intervalColumns=["first", "last", "category", "site", "tokens"],
                reused=dict(modules=reused, price=common),
                removed=dict(modules=REMOVED, price=removed), added=dict(modules=added, price=new_cost),
                oldPositiveWithSupport=original, positiveWithSupport=current,
                delta=combine((1, current), (-1, original)))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for arg in ("translations", "entry", "body"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print(json.dumps(report(args.translations, args.entry, args.body), sort_keys=True, indent=2))
