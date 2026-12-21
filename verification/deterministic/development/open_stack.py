"""Public stack projection, role boundaries and checks for one development job."""
from pathlib import Path
import os

import catalog as c
from predecessor import digest, require, same

ROOT = "EntryAudit"
SRC = "tests/framework/finite-open/"
PROJECT = SRC + "ProjectEntry.lean"
COST = "verification/deterministic/finite-cost/"
PINS = [COST + "inputs.sha256", COST + "open.sha256"]
INVENTORY = "d82fda8d742b5e2cf841f8e022afdb18eb4655016193a41bbc26f5c369a69fc0"
GENERATED = ("BitStack.entryBody", [PROJECT, *PINS], [])
GROUPS = {
    "program": "StackProgram",
    "header": "StackHeader",
    "emitter": "ProjectEntry",
    "entry": "OpenEntry",
    "model": "OpenModel",
    "client": "ParametricClient OpenClient",
    "provider": "OpenProvider",
    "witness": "OpenWitness",
    "link": "EntryLink OpenLink",
    "outcome": "OpenOutcome",
    "controls": "OpenClientControls OpenControls",
    "audit": "OpenAudit EntryAudit",
}
GROUP = {m: group for group, names in GROUPS.items() for m in names.split()}
FLAT = sorted(set(GROUP) - {"StackProgram", "StackHeader", "OpenEntry"})
LINK = "program entry model client header provider link"
END = LINK + " witness outcome controls helpers audit"
PATHS = {
    "ProjectEntry": "program", "OpenEntry": "", "OpenModel": "", "ParametricClient": "",
    "OpenClient": "entry model client", "OpenClientControls": "entry model client",
    "OpenProvider": "header model", "OpenWitness": "program", "EntryLink": "",
    "OpenLink": LINK, "OpenOutcome": LINK + " witness",
    "OpenControls": LINK + " witness outcome controls",
    "OpenAudit": END, "EntryAudit": END + " emitter",
    "StackHeader": "", "StackProgram": "",
}


def active(case):
    return case["root"] == ROOT


def group(name):
    if name.startswith("Theseus."):
        return "shared"
    if name.startswith("tests.framework."):
        return "helpers"
    require(name in GROUP, f"unregistered stack module {name}")
    return GROUP[name]


def location(case, name):
    return Path(group(name), c.obj(name)) if active(case) else Path(c.obj(name))


def shared(work, case):
    return work / "shared" if active(case) else work


def paths(tag):
    if tag.startswith("compile-"):
        name = tag.removeprefix("compile-")
        role = group(name)
        names = role if role in {"shared", "helpers"} else PATHS[name]
    elif tag == "project-OpenEntry":
        names = "program"
    elif tag in {"support", "write-StackProgram", "read-StackProgram", "write-StackHeader", "read-StackHeader"}:
        names = ""
    else:
        require(tag in {"objects", "closure", "replay", "fresh"}, f"unregistered stack stage {tag}")
        names = PATHS[ROOT]
    return list(dict.fromkeys(names.split() + ["shared"]))


def worker(work, case, system, tag, default):
    if not active(case):
        return default
    roots = [str(work / sub) for sub in paths(tag)]
    return dict(default, LEAN_PATH=os.pathsep.join(roots + system["roots"]))


def check_plan(case):
    same(sorted(case["native"]), ["OpenEntry", "StackHeader", "StackProgram"], "stack translations")
    same(case["native"]["OpenEntry"], dict(zip(["definition", "files", "flags"], GENERATED)),
         "projection recipe")
    order, graph = case["order"], case["graph"]
    same(sorted(n for n in graph if "." not in n), sorted(GROUP), "stack modules")
    require(set(GROUP) <= set(order), "prebuilt stack module")
    same(graph["OpenEntry"]["imports"], ["Theseus.Declarations"], "projection imports")
    same(graph["ProjectEntry"]["imports"], ["StackProgram"], "projector imports")
    same(graph[ROOT]["imports"], ["StackProgram", "ProjectEntry", "OpenAudit"], "stack entry audit")
    for first, second in [("ProjectEntry", "OpenEntry"), ("OpenClient", "StackHeader"),
                          ("OpenLink", "OpenWitness"), ("OpenOutcome", "OpenAudit")]:
        require(order.index(first) < order.index(second), f"{first} must precede {second}")
    for name in order:
        seen, todo = set(), list(graph[name]["imports"])
        allowed = paths("compile-" + name)
        while todo:
            dep = todo.pop()
            if dep in seen or dep.split(".")[0] in c.EXTERNAL:
                continue
            require(dep in graph and group(dep) in allowed, f"hidden input {dep} in {name}")
            seen.add(dep)
            todo.extend(graph[dep]["imports"])
    pins = inventory()
    files = {desc["path"] for name, desc in graph.items() if name not in case["native"]}
    files.update(f for unit in case["native"].values() for f in unit["files"])
    for path in sorted(files):
        same(digest(c.ROOT / path), pins.get(path), "stack input " + path)


def inventory():
    # The open inventory also pins the original inventory of shared inputs.
    pins = {PINS[1]: INVENTORY}
    for rel in reversed(PINS):
        path = c.ROOT / rel
        same(digest(path), pins[rel], "stack inventory " + rel)
        for line in path.read_text().splitlines():
            sha, name = line.split("  ")
            require(name not in pins, f"duplicate stack input {name}")
            pins[name] = sha
    return pins


def pin(name):
    return inventory()["@" + name + ".lean"]


def projection(log, output, write=False):
    expected = pin("OpenEntry")
    same(digest(log), expected, "emitted projection")
    if write:
        with output.open("xb") as stream:
            stream.write(log.read_bytes())
    same(digest(output), expected, "projected entry bytes")


def reports(tag):
    if tag == "compile-EntryAudit":
        names = ["BitStack.EntryAudit." + s for s in "projected duplicateRejected noEntry badSignature".split()]
    elif tag == "compile-OpenAudit":
        methods = "operations caller linked witness classified"
        engine = "Certified.project Provider.owned Provider.prefix Sound.invariant"
        controls = ("changedEntry ambiguous dropped omitted wrongOrder staleCodes notClosed uncovered "
                    "zeroDivisor overflowingQuotient")
        names = (["BitStack." + s for s in methods.split()] +
                 ["Theseus.Framework.Finite." + s for s in engine.split()] +
                 ["BitStack." + s for s in controls.split()])
    else:
        return []
    shorter = {"Theseus.Framework.Finite.Sound.invariant": "propext, Quot.sound",
               "BitStack.notClosed": "propext, Classical.choice", "BitStack.uncovered": "propext"}
    return [f"'{n}' does not depend on any axioms" if n in {"BitStack.omitted", "BitStack.staleCodes"}
            else f"'{n}' depends on axioms: [{shorter.get(n, 'propext, Classical.choice, Quot.sound')}]"
            for n in names]


def compile_output(tag, lines):
    if tag.removeprefix("compile-") in GROUP:
        same(lines, reports(tag), "stack compiler output for " + tag)
