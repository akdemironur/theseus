"""Public stack projection, role boundaries and checks for one development job."""
from pathlib import Path
import os
import runpy

import catalog as c
from predecessor import digest, require, same

ROOT = "LinkedRows"
SRC = "tests/framework/finite-open/"
PROJECT = SRC + "ProjectEntry.lean"
COST = "verification/deterministic/finite-cost/"
ROWS = "tests/framework/finite-rows/"
ROW_MODULES = {"ClientRows": "client", "ProviderRows": "provider", "LinkedRows": "linked"}
INSPECTIONS = [*ROW_MODULES, "LiveCalls", "LiveInstall"]
ROW_SOURCES = {
    ROWS + "LiveCalls.lean": "01b572b490c34aa5c1dae28b394aaf76d931478c6450cd790e4310c8fc1f84b6",
    ROWS + "LiveInstall.lean": "f18776b77cbeddd94e7af351bcb6dd336a7d8c135a7743bd0e7902f9919fe3f5",
    ROWS + "ClientRows.lean": "0ba51de87f4aa5549ffa2bd0423e94f94a26596ce51c4dae882576ed0eae2aa3",
    ROWS + "ProviderRows.lean": "f29d2c4691f487ee92e7a7630bb79e5a1728e41cc76a96deb2fbca2c37e6a2ca",
    ROWS + "LinkedRows.lean": "8e12b21eaecc91097408f2cf0a1ae30e1f08c86e5d83d9e37532f85712bfee83",
}
ROW_TOOLS = {
    COST + "rows.py": "9d26696a1227c677155563fb096752fd95b13db2551e3562bec4f2d7793c4874",
    COST + "open.py": "e3d7d39c0f4648bf6b0da91c59c457016721db1764116cae720e57f40d0abd5d",
    # Pinned by open.sha256 and checked before the reader imports them.
    COST + "stack.py": None, COST + "check.py": None,
}
PINS = [COST + "inputs.sha256", COST + "open.sha256"]
INVENTORY = "e9dca39ceade239d16cc79471e164cb99030e4939046b2e9be897c10e4d2493d"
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
    "calls": "LiveCalls", "install": "LiveInstall",
    "clientRows": "ClientRows", "providerRows": "ProviderRows", "handoff": ROOT,
}
GROUP = {m: group for group, names in GROUPS.items() for m in names.split()}
FLAT = sorted(set(GROUP) - {"StackProgram", "StackHeader", "OpenEntry"} - set(INSPECTIONS))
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
    "LiveCalls": "model", "LiveInstall": "calls link program header model provider",
    "ClientRows": "entry model client calls", "ProviderRows": "header model provider",
    ROOT: END + " emitter calls install clientRows providerRows handoff",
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
    same(graph["EntryAudit"]["imports"], ["StackProgram", "ProjectEntry", "OpenAudit"], "stack entry audit")
    same(graph["LiveCalls"]["imports"], ["OpenModel", "Theseus.Framework.FiniteClient"], "call inspector imports")
    same(graph["LiveInstall"]["imports"], ["LiveCalls", "EntryLink", "StackProgram", "OpenProvider"],
         "installation inspector imports")
    same(graph["ClientRows"]["imports"], ["OpenClient", "LiveCalls"], "stack caller row imports")
    same(graph["ProviderRows"]["imports"], ["OpenProvider"], "stack provider row imports")
    same(graph[ROOT]["imports"], ["EntryAudit", "ClientRows", "ProviderRows", "LiveInstall"], "stack live imports")
    require(order[-1] == ROOT, "row inspections must precede the installed certificate audit")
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
    pins = inventory() | ROW_SOURCES
    for path, pin in ROW_TOOLS.items():
        same(digest(c.ROOT / path), pin or pins[path], "stack reader " + path)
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


def row_reader():
    # Only the finite-open job uses this reader. Review its entire code
    # path before loading it, including the imports under finite-cost.
    pins = inventory()
    for path, expected in ROW_TOOLS.items():
        source = c.ROOT / path
        require(source.resolve() == source, "indirect stack reader " + path)
        same(digest(source), expected or pins[path], "stack reader " + path)
    return runpy.run_path(str(c.ROOT / COST / "rows.py"))


def compile_output(tag, lines, folder=None):
    name = tag.removeprefix("compile-")
    if name in ROW_MODULES:
        require(folder is not None, "missing stack trial directory")
        native = folder / "translations"
        reader = row_reader()
        streams, report = reader["expected"](native, native / "OpenEntry.lean")
        role = ROW_MODULES[name]
        # Bind the bytes, including line endings, to this job's inputs.
        for module, part in ROW_MODULES.items():
            if name == ROOT or part == role:
                log = folder / f"compile-{module}.log"
                require(log.is_file() and log.resolve() == log.absolute(), "indirect row log")
                reader["check"](part, log.read_bytes(), streams[part])
        same(lines, streams[role], "stack compiler output for " + tag)
        if name == ROOT:
            return report
    elif name in GROUP:
        same(lines, reports(tag), "stack compiler output for " + tag)
