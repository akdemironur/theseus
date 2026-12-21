"""Reconcile two producer/consumer traces for the fixed B destructor edit."""
import argparse
import json
from pathlib import Path
import runpy
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCES = ROOT / "tests/framework/edits"
CHOICE = HERE.parents[1] / "choice/check.py"
c = SimpleNamespace(**runpy.run_path(str(CHOICE)))
ARMS = ("BindingPrice", "FactPrice")
MODULES = (*ARMS, "PriceAudit")
ROLES = ("origin", "mapped", "capture", "dispatch", "rejectMap", "rejectReplay")
METRICS = ("elaboration", "checking", "raw")
TOOLS = (CHOICE, ROOT / "tests/framework/choice/CommandCost.lean", ROOT / "tests/framework/KernelDeps.lean")
OBSERVED = HERE / "commands.json"
PIN = "3fda73a905e870bd39a27c98ac5d10d5b255ad68af468dee5b3422696f79d395"


def source_hashes():
    sources = [SOURCES / (m + ".lean") for m in MODULES] + list(TOOLS)
    return {str(p.relative_to(ROOT)): c.digest(p) for p in sources}


def axioms(names):
    return [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]


def acknowledgements():
    equal = [f"equal statements BindingPrice.{r} and FactPrice.{r}" for r in ROLES[1:]]
    used = [f"verified {m} producer, mapped consumer, capture, dispatch and both failures" for m in ARMS]
    return axioms(["PriceAudit.bindingLink", "PriceAudit.factLink"]) + equal + used


def trace(name, lines):
    c.require(type(lines) is list and len(lines) == 2 * len(ROLES), "command count")
    roots = [name + "." + r for r in ROLES]
    c.same(lines[len(ROLES):], axioms(roots), "axiom inventory")
    costs, last = {}, 0
    for role, root, line in zip(ROLES, roots, lines):
        row = c.spans(c.parse(line), root, "observer", 0)
        c.require(last <= row["start"], "overlapping commands")
        last = row["stop"]
        costs[role] = {k: row["costs"][k] for k in METRICS}
    return costs


def total(rows, roles):
    c.require(len(set(roles)) == len(roles), "duplicate charge")
    return {k: sum(rows[r][k] for r in roles) for k in METRICS}


def groups(rows):
    result = {
        "mapOnly": total(rows, ROLES[:2]),
        "revalidateOnly": total(rows, ("origin", "capture", "dispatch")),
        "addMap": total(rows, ("mapped",)),
        "addRevalidation": total(rows, ("capture", "dispatch")),
        "accepted": total(rows, ROLES[:4]),
        "rejectionsAfterOrigin": total(rows, ROLES[4:]),
        "allCommands": total(rows, ROLES),
    }
    for a, b in (("mapOnly", "addRevalidation"), ("revalidateOnly", "addMap")):
        c.same(total(result, (a, b)), result["accepted"], "order partition")
    return result


def report(raw):
    c.same(sorted(raw), ["logs", "sources"], "top-level fields")
    c.same(raw["sources"], source_hashes(), "measured proof or reader changed")
    logs = raw["logs"]
    c.same(sorted(logs), sorted((*MODULES, "replay")), "role inventory")
    c.same(logs["PriceAudit"], acknowledgements(), "audit mismatch")
    c.same(logs["replay"], ["replaying " + m for m in reversed(MODULES)], "module replay")
    arms = {}
    for arm in ARMS:
        rows = trace(arm, logs[arm])
        arms[arm] = {**rows, **groups(rows)}
    direct, fact = (arms[a] for a in ARMS)
    delta = {r: {k: fact[r][k] - direct[r][k] for k in METRICS} for r in direct}
    return dict(arms=arms, factMinusBinding=delta, units="raw Lean heartbeats", pairedTrials=0)


def extract(folder):
    """Reconcile preserved receipts in their original location."""
    f = c.canonical(folder)
    objects = [f / "objects" / (m + ".olean") for m in MODULES]
    c.inventory(f / "objects", [p.name for p in objects])
    c.inventory(f / "src", [m + ".lean" for m in MODULES])
    search = c.text(f / "path").removesuffix("\n")
    c.same(search.split(":")[:2], [str(f / "objects"), str(f / "tool")], "search priority")
    logs = {}
    for index, module in zip(("01", "02", "04", "05"), (*MODULES, "replay"), strict=True):
        directory = f / "logs" / index
        read = lambda name: c.text(directory / name)
        c.same([read("status"), read("stderr"), read("path")], ["0\n", "", search + "\n"], module)
        if module == "replay":
            command = "leanchecker -v " + " ".join(MODULES)
            inputs = objects
        else:
            source = f / "src" / (module + ".lean")
            obj = objects[MODULES.index(module)]
            c.same(c.digest(source), c.digest(SOURCES / source.name), "source drift")
            c.same(c.digest(directory / "source.lean"), c.digest(source), "compiled copy")
            command = f"lean -j1 -DElab.async=false -R {source.parent} -o {obj} {source}"
            inputs = [source, obj]
        c.same(read("cmd"), f"cd {f}\nLEAN_NUM_THREADS=1 LEAN_PATH={search} {command}\n", "command")
        expected = [*inputs, directory / "stdout", directory / "stderr"]
        c.same(read("inputs"), "".join(f"{c.digest(p)}  {p}\n" for p in expected), "receipt")
        lines = read("stdout").splitlines()
        c.same(read("stdout"), "\n".join(lines) + "\n", "noncanonical log")
        logs[module] = lines
    return dict(sources=source_hashes(), logs=logs)


def observed():
    c.same(c.digest(OBSERVED), PIN, "observation changed")
    return c.read(OBSERVED)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path)
    parser.add_argument("--new", action="store_true", help="read a separate observation")
    args = parser.parse_args()
    if args.new and not args.evidence:
        parser.error("--new needs --evidence")
    try:
        data = extract(args.evidence) if args.evidence else observed()
        if not args.new:
            c.same(data, observed(), "recorded observation")
        print(json.dumps(report(data), sort_keys=True, indent=2))
    except (KeyError, IndexError, TypeError, OSError, ValueError) as exc:
        parser.error(str(exc))
