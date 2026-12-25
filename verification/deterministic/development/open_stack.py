"""Public stack projection, role boundaries and checks for one development job."""
from pathlib import Path
import os
import re
from hashlib import sha256

import catalog as c
from predecessor import digest, require, same

ROOT = "LinkedRows"
SRC = "tests/framework/finite-open/"
PROJECT = SRC + "ProjectEntry.lean"
ROWS = "tests/framework/finite-rows/"
ROW_MODULES = {"ClientRows": "client", "ProviderRows": "provider", "LinkedRows": "linked"}
INSPECTIONS = [*ROW_MODULES, "LiveCalls", "LiveInstall"]
ABSTRACT = "tests/framework/finite-hidden/"
CLIENT = "tests/framework/finite/client.cpp"
PROVIDER = ROWS + "provider.txt"
FIXTURES = "verification/deterministic/development/finite-open.sha256"
INVENTORY = "1bae55146ad89906dc97e25ae35f1984753cbe461cc06ced06e03a93ca879943"
GENERATED = ("BitStack.entryBody", [PROJECT], [])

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
    # leanchecker resolves every library file against the search path for
    # each target. Keep the large external roots first for all stages so
    # the inventory and replay see the same paths and reject shadowing.
    return dict(default, LEAN_PATH=os.pathsep.join(system["roots"] + roots))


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
    # Only the example and its independent observations are fixed across runs.
    # The driver binds every current dependency, object and trace to this run.
    fixtures = {PROVIDER}
    for name, desc in graph.items():
        if name in case["native"]:
            fixtures.update(case["native"][name]["files"])
            continue
        same([desc["base"], desc["path"]], list(c.source(name)), "stack source " + name)
        if name in GROUP:
            fixtures.add(desc["path"])
        require(not name.startswith("Theseus.Applications.") and
                (not name.startswith("Theseus.Library.") or name == "Theseus.Library.Execution"),
                "unexpected stack proof dependency " + name)
    pins = inventory()
    same(sorted(pins), sorted(fixtures | {"@" + n + ".lean" for n in case["native"]}),
         "stack fixture inventory")
    for path in sorted(fixtures):
        same(digest(c.ROOT / path), pins[path], "stack input " + path)


def inventory():
    path = c.ROOT / FIXTURES
    same(digest(path), INVENTORY, "stack inventory")
    return {name: stamp for stamp, name in (row.split("  ") for row in path.read_text().splitlines())}


def pin(name):
    return inventory()["@" + name + ".lean"]


def native_stamp(payload):
    """Compare all bytes except the single Clang 22 distributor/version comment."""
    lines = payload.split(b"\n", 4)
    require(len(lines) == 5 and re.fullmatch(rb"-- Clang (?:[^\r\n]* )?clang version 22\.[^\r\n]+", lines[3]),
            "unexpected stack compiler banner")
    lines[3] = b"-- Clang 22"
    return sha256(b"\n".join(lines)).hexdigest()


def check_native(path, name):
    same(native_stamp(path.read_bytes()), pin(name), "native stack translation")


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


def expected_rows():
    """Follow the nine C++ calls through the reviewed two-bit transition table."""
    provider = (c.ROOT / PROVIDER).read_text().splitlines()
    rows = {}
    for i, line in enumerate(provider[:36]):
        key, before, after, reply, route = line.split()
        rows[key, int(before)] = i, int(after), int(reply), route
    require(len(rows) == 36, "incomplete provider table")
    clients, calls = [], []
    state = 0
    for line, source in enumerate((c.ROOT / CLIENT).read_text().splitlines(), 1):
        match = re.fullmatch(r"    int \w+ = (\w+)\(storage\);", source)
        if not match:
            continue
        op = match[1]
        row, after, reply, route = rows[op, state]
        field = {"stack_open": "create", "stack_close": "release"}.get(op, "step")
        if op.startswith("push_") and not reply:
            clients.append("rejected successful full push and same-type table swap with dead reference")
        site = f"{CLIENT}:{line}:{match.start(1)+1}"
        clients.append(f"{len(calls)} {site} Theseus.Framework.Finite.Table.{field} {op} "
                       f"{state} -> {after} returns {reply}")
        calls.append(dict(site=site, row=row, route=route, reply=reply))
        state = after
    answer = sum(v["reply"] * 10**i for i, v in enumerate(calls))
    require(len(calls) == 9 and state == 0 and answer == 20120111, "stack result or storage")
    clients.append("BitStack.caller checked 9 public calls through Resume.finish and Finish.ret")
    linked = ["BitStack.linked checked the live caller, provider, projections, sequences and safety",
              "rejected two table proxies, a sequence proxy and a normal-result proxy"]
    return {"provider": provider, "client": clients, "linked": linked}, dict(
        calls=calls, answer=answer, rows=len(rows), entry=pin("OpenEntry"), scope="public stack proof structure")


def compile_output(tag, lines, folder=None):
    name = tag.removeprefix("compile-")
    if name in ROW_MODULES or name in {"StackCalls", "HiddenAudit"}:
        require(folder is not None, "missing stack trial directory")
        # Check the raw log at compilation and again before reporting either result.
        def check(module, part, expected):
            log = folder / f"compile-{module}.log"
            require(log.is_file() and log.resolve() == log.absolute(), "indirect row log")
            require(log.read_bytes() == ("\n".join(expected) + "\n").encode(), part + " stream mismatch")
            if module == name:
                same(lines, expected, "stack compiler output for " + tag)

        if name in {"HiddenAudit", ROOT}:
            check("HiddenAudit", "abstract audit", reports("compile-HiddenAudit"))
            if name == "HiddenAudit":
                return
        streams, report = expected_rows()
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
