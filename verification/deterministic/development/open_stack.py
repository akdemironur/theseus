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
    ROWS + "ProviderRows.lean": "f735c2fed6494d064df316f31be722b0579fe65cecfb9c07bc5fbe0443a63c1b",
    ROWS + "LinkedRows.lean": "674d67fb45bd0bdcb0690365c64a27f6bd3a3934f2d293da73be6ee557bee48d",
}
ABSTRACT = "tests/framework/finite-hidden/"
HIDDEN_SOURCES = {
    "Theseus/Framework/PublicEntry.lean": "78c6e391842df7c043b9a8ae4e47d8a084be8e86d5974997a3570c8cfc4b2043",
    ABSTRACT + "HiddenAudit.lean": "dbdf16e14c29cf1a086f70ebc1b5fcc2f9858707b29691e1410da281a77826e4",
    ABSTRACT + "HiddenClient.lean": "b7f26950fd44c6a944c1b98d7012a4f894f8e7b955a0187b87bd34c531761c0a",
    ABSTRACT + "HiddenControls.lean": "e2968f9c9d0b48ce39aafce60bf15bba7b3f78255437562d3b961fb4ab68a4c2",
    ABSTRACT + "HiddenInstall.lean": "c694cbad241cfb8bc816abe9ed6fb6512cb3c325a0ebaf487c799e8eaa86e63b",
    ABSTRACT + "HiddenLink.lean": "116fbe42ab747a4a20bc17f461e900002bb373054f1a54bcbce4e2e33b6085a8",
    ABSTRACT + "HiddenOutcome.lean": "260a81429c2f6031c194933dd760a51cab3153082de1022a304b67d1d71264f7",
    ABSTRACT + "HiddenSequences.lean": "85408058f91fd1285ca627f12c92918f76ea5d4df4a5e815f727c3e085cefc39",
    ABSTRACT + "HiddenTable.lean": "716054340aa1eac5618fee4b25e39aafec16cd5dc8271c04c13386ea494b5e09",
    ABSTRACT + "StackCalls.lean": "5884fc5034c8bd019909f01214986bf311d05ad929f138d0c556bfe538feaac6",
    ABSTRACT + "StackConsumer.lean": "ebb3cb2224d809f1c0d53e95e542492ec7d180fcc6a047f58973247ef6ff4717",
    ABSTRACT + "StackContract.lean": "d91b0d3c6dd33eb17eaca608342cbd2b027466531cf748b9e59c38c26197e639",
    ABSTRACT + "StackIsolation.lean": "cf9b360a220c615195b8ad7e046ecf48f618c3306821701f6aee9ee1cc5ae6ca",
    ABSTRACT + "StackLibrary.lean": "bc0aa94a4b97be123817ee70bbefbc92b0c7af6d7c37ad64834b4998b069e868",
    ABSTRACT + "StackRepresentation.lean": "b9231e6ea5f73a324211383b92eb90ea033fc0e0ec4b20670143c6520bfedd2c",
}
# Resolve each flat module against its reviewed dependencies only. Never generate
# the visibility policy from the graph that the submitted proof supplies.
HIDDEN = {
    "HiddenTable": "Theseus.Framework.FiniteAPI",
    "StackContract": "HiddenTable",
    "HiddenClient": "HiddenTable Theseus.Framework.FiniteClient Theseus.Framework.PublicEntry",
    "StackConsumer": "OpenEntry StackContract HiddenClient",
    "StackIsolation": "StackConsumer",
    "StackRepresentation": "StackContract",
    "StackLibrary": "StackHeader StackRepresentation Theseus.Framework.FiniteMode",
    "HiddenInstall": "EntryLink HiddenTable Theseus.Framework.PublicEntry",
    "HiddenLink": "StackProgram StackConsumer StackLibrary HiddenInstall",
    "HiddenSequences": "HiddenTable Theseus.Framework.FiniteLink",
    "HiddenOutcome": "HiddenLink OpenWitness Theseus.Framework.FiniteOutcome",
    "HiddenControls": "StackIsolation HiddenOutcome",
    "StackCalls": "HiddenLink",
    "HiddenAudit": "HiddenSequences HiddenControls StackCalls tests.framework.PackageScope",
}
ROW_TOOLS = {
    COST + "rows.py": "9d26696a1227c677155563fb096752fd95b13db2551e3562bec4f2d7793c4874",
    COST + "open.py": "03573404b976df23f846fc2943bef799da9a679e2b2df4a9875b945f2eba80fc",
    # Pinned by open.sha256 and checked before the reader imports them.
    COST + "stack.py": None, COST + "check.py": None,
}
PINS = [COST + "inputs.sha256", COST + "open.sha256"]
INVENTORY = "d69e30e6e424c21bad8083defc2e93fdb47d5fe1d7c06e4b207c5f36bfcc8204"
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
    "entryLink": "EntryLink", "link": "OpenLink",
    "outcome": "OpenOutcome",
    "controls": "OpenClientControls OpenControls",
    "audit": "OpenAudit EntryAudit",
    "calls": "LiveCalls", "install": "LiveInstall",
    "clientRows": "ClientRows", "providerRows": "ProviderRows", "handoff": ROOT,
    **{name: name for name in HIDDEN},
}
GROUP = {m: group for group, names in GROUPS.items() for m in names.split()}
FLAT = sorted(set(GROUP) - {"StackProgram", "StackHeader", "OpenEntry"} - set(INSPECTIONS) - set(HIDDEN))
LINK = "program entry model client header provider entryLink link"
END = LINK + " witness outcome controls helpers audit"
PATHS = {
    "ProjectEntry": "program", "OpenEntry": "", "OpenModel": "", "ParametricClient": "",
    "OpenClient": "entry model client", "OpenClientControls": "entry model client",
    "OpenProvider": "header model", "OpenWitness": "program", "EntryLink": "",
    "OpenLink": LINK, "OpenOutcome": LINK + " witness",
    "OpenControls": LINK + " witness outcome controls",
    "OpenAudit": END, "EntryAudit": END + " emitter",
    "StackHeader": "", "StackProgram": "",
    "LiveCalls": "model", "LiveInstall": "calls entryLink program header model provider",
    "ClientRows": "entry model client calls", "ProviderRows": "header model provider",
    ROOT: END + " emitter calls install clientRows providerRows handoff " + " ".join(HIDDEN),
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


def hidden_paths():
    paths = {}
    for name, imports in HIDDEN.items():
        visible = []
        for dep in imports.split():
            role = group(dep)
            if role == "shared":
                continue
            visible.append(role)
            if role != "helpers":
                visible.extend((paths[dep] if dep in HIDDEN else PATHS[dep]).split())
        paths[name] = " ".join(dict.fromkeys(visible))
    return paths


PATHS.update(hidden_paths())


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
    require(set(GROUP) | {"Theseus.Framework.PublicEntry"} <= set(order), "prebuilt stack module")
    require(len(set(order)) == len(order) and set(order) == {m for m in graph if graph[m]["compile"]},
            "stack compile inventory")
    same(graph["OpenEntry"]["imports"], ["Theseus.Declarations"], "projection imports")
    same(graph["ProjectEntry"]["imports"], ["StackProgram"], "projector imports")
    same(graph["EntryAudit"]["imports"], ["StackProgram", "ProjectEntry", "OpenAudit"], "stack entry audit")
    same(graph["LiveCalls"]["imports"], ["OpenModel", "Theseus.Framework.FiniteClient"], "call inspector imports")
    same(graph["LiveInstall"]["imports"], ["LiveCalls", "EntryLink", "StackProgram", "OpenProvider"],
         "installation inspector imports")
    same(graph["ClientRows"]["imports"], ["OpenClient", "LiveCalls"], "stack caller row imports")
    same(graph["ProviderRows"]["imports"], ["OpenProvider"], "stack provider row imports")
    same(graph["EntryLink"]["imports"], ["Theseus.Framework.FiniteLink"], "shared entry link imports")
    for name, imports in HIDDEN.items():
        same(graph[name]["imports"], imports.split(), name + " imports")
        same(graph[name]["path"], ABSTRACT + name + ".lean", name + " input")
    same(graph[ROOT]["imports"], ["ProjectEntry", "StackIsolation", "EntryAudit", "ClientRows",
                                  "ProviderRows", "LiveInstall", "HiddenAudit"], "stack live imports")
    require(order[-1] == ROOT, "row inspections must precede the installed certificate audit")
    for first, second in [("ProjectEntry", "OpenEntry"), ("OpenClient", "StackHeader"),
                          ("StackIsolation", "OpenModel"), ("StackIsolation", "StackHeader"),
                          ("OpenLink", "OpenWitness"), ("OpenOutcome", "OpenAudit")]:
        require(order.index(first) < order.index(second), f"{first} must precede {second}")
    done = set()
    for name in order:
        seen, todo = set(), list(graph[name]["imports"])
        allowed = paths("compile-" + name)
        while todo:
            dep = todo.pop()
            if dep in seen or dep.split(".")[0] in c.EXTERNAL:
                continue
            require(dep in graph and group(dep) in allowed, f"hidden input {dep} in {name}")
            require(not graph[dep]["compile"] or dep in done, f"{dep} must precede {name}")
            seen.add(dep)
            todo.extend(graph[dep]["imports"])
        if name in HIDDEN:
            same(sorted(m for m in GROUP if group(m) in allowed), sorted(seen.intersection(GROUP)),
                 name + " flat visibility")
        done.add(name)
    pins = inventory() | ROW_SOURCES | HIDDEN_SOURCES
    for path, pin in ROW_TOOLS.items():
        same(digest(c.ROOT / path), pin or pins[path], "stack reader " + path)
    files = {desc["path"] for name, desc in graph.items() if name not in case["native"]}
    files.update(f for unit in case["native"].values() for f in unit["files"])
    require(HIDDEN_SOURCES.keys() <= files, "missing hidden stack input")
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
    hidden = tag == "compile-HiddenAudit"
    local = "BitStack.Abstract." if hidden else "BitStack."
    if tag == "compile-EntryAudit":
        names = ["BitStack.EntryAudit." + s for s in "projected duplicateRejected noEntry badSignature".split()]
    elif tag == "compile-OpenAudit" or hidden:
        methods = "operations caller linked witness classified"
        engine = "Certified.project "
        controls = "changedEntry ambiguous dropped omitted wrongOrder "
        if hidden:
            engine += "Hidden.pack Hidden.use Certified.hidden "
            controls += "assumingFull impossibleFull "
        engine += "Provider.owned Provider.prefix Sound.invariant"
        controls += "staleCodes notClosed uncovered zeroDivisor overflowingQuotient"
        finite = "Theseus.Framework.Finite."
        names = [finite + "Certified.publicSequences"] if hidden else []
        names += ["BitStack.witness" if s == "witness" else local + s for s in methods.split()]
        names += [finite + s for s in engine.split()]
        names += [local + s for s in controls.split()]
    else:
        return []
    shorter = {"Theseus.Framework.Finite.Sound.invariant": "propext, Quot.sound",
               local + "notClosed": "propext, Classical.choice", local + "uncovered": "propext"}
    return [f"'{n}' does not depend on any axioms" if n in {local + "omitted", local + "staleCodes"}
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
    if name in ROW_MODULES or name in {"StackCalls", "HiddenAudit"}:
        require(folder is not None, "missing stack trial directory")
        reader = row_reader()
        # Check the raw log at compilation and again before reporting either result.
        def check(module, part, expected):
            log = folder / f"compile-{module}.log"
            require(log.is_file() and log.resolve() == log.absolute(), "indirect row log")
            reader["check"](part, log.read_bytes(), expected)
            if module == name:
                same(lines, expected, "stack compiler output for " + tag)

        if name in {"HiddenAudit", ROOT}:
            check("HiddenAudit", "abstract audit", reports("compile-HiddenAudit"))
            if name == "HiddenAudit":
                return
        native = folder / "translations"
        streams, report = reader["expected"](native, native / "OpenEntry.lean")
        if name in {"StackCalls", ROOT}:
            # The same nine calls, source coordinates, rejection and replies come
            # from the checked main projection. Only the proven caller changes.
            client = streams["client"]
            require(len(client) == 11 and client[-1].startswith("BitStack.caller "), "stack call trace")
            check("StackCalls", "abstract calls", [*client[:-1], client[-1].replace(
                "BitStack.caller ", "BitStack.Abstract.caller ", 1)])
        for module, part in ROW_MODULES.items():
            if name == ROOT or name == module:
                check(module, part, streams[part])
        if name == ROOT:
            return report
    elif name in GROUP:
        same(lines, reports(tag), "stack compiler output for " + tag)
