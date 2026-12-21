"""Versioned, closed registration for public development roots, never transfer inputs."""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "verification/continuation"), str(ROOT / "scripts")]
from predecessor import canonical, digest, key, require

SCHEMA = 1
PLAN = {
    "views": "ViewsAudit",
    "mixed": "MixedAudit",
    "recurrence": "RecurrenceAudit",
    "invariant": "InvariantAudit",
    "auxiliary": "AuxiliaryAudit",
    "propagation": "PropagationAudit",
    "tree": "TreeAudit",
    "finite": "StackAudit",
}
SMOKE = {"tree-stack": "Theseus.Framework.TreeStack", "tree-witness": "TreeWitness"}
CASES = {**PLAN, **SMOKE}
# Owned engine modules are always compiled, even if old objects happen to exist.
ENGINES = set("""Structural Intervals Wrapped Segments RecursiveView Refinement MixedTable
    Progress Expression Binding Shift Transport JointLoop Occurrence Recurrence Invariant InvariantProof
    InvariantReplay Auxiliary AuxiliaryMode Propagation PropagationProof
    Tree TreeStack TreeContract TreeMeasure Finite FiniteAPI FiniteClient FiniteSequence
    FiniteMode FiniteLink FiniteWitness""".split())
TESTS = {
    "views": """Chain ChainDescription ChainLink MixedAudit MixedLink MixedList MixedWitness
        Prefix Queue QueueDescription RefineQueue RefineUnique Unique ViewsAudit""",
    "synthesis": """RecurrenceActivation RecurrenceAudit RecurrenceCall RecurrenceCases
        RecurrenceChecksum RecurrenceControls RecurrenceFrame RecurrenceLoop RecurrencePhysical
        RecurrenceSeries RecurrenceSeriesCall InvariantAudit InvariantCases InvariantControls
        InvariantList InvariantSeries AuxiliaryAudit AuxiliaryCases AuxiliaryChecksum
        AuxiliaryControls AuxiliaryReverse PropagationAudit PropagationCases PropagationChecksum
        PropagationControls PropagationErase PropagationReverse PropagationScan PropagationSeries
        PropagationStride""",
    "tree": "TreeAudit TreeBody TreeCaller TreeDiagnostic TreeLink TreeWitness",
    "finite": "StackAudit StackClient StackControls StackLink StackModel StackProvider StackWitness",
    "": "ConditionsLoop WhileSearch",
}
FLAT = {m: str(Path("tests/framework") / group) for group, names in TESTS.items()
        for m in names.split()}
# Only exposed by the individual phase selector. Keep the fixed panel stable.
PHASE_ONLY = {
    "views": """MatchQueue MatchUnique MatchAudit DirectQueue DirectUnique DirectQueueLink DirectUniqueLink
        DirectControls DirectAudit""",
    "synthesis": """ChainCompareLaw ChainCompareCaller ChainCompareLibrary ChainCompareManual
        ChainCompareSearch ChainCompareRun ChainCompareControls ChainCompareAudit
        TemplateFacts TemplateScan TemplateStride TemplateSeries TemplateErase TemplateReverse
        TemplateChecksum TemplateAudit RemoveFacts RemoveMode RemoveSites RemoveControls RemoveAudit
        PhysicalScan PhysicalProgress PhysicalInvoke PhysicalReject PhysicalMixedAudit
        OwnedProgress OwnedProgressWalk OwnedProgressInvoke OwnedProgressCases OwnedProgressAudit
        EraseHelperLaw EraseHelperRun EraseHelperControls EraseHelperAudit
        AuxiliaryTree AuxiliaryTreeRun AuxiliaryTreeControls
        AuxiliaryTreeAudit AuxiliaryTreeCells AuxiliaryTreeRead AuxiliaryTreeStep AuxiliaryTreeSweep
        AuxiliaryTreeCheck AuxiliaryTreeCellsAudit""",
}
SUPPORT = ["tests.framework." + m for m in ("KernelDeps", "AuditModules", "AuditParts")]
LIB = "examples/library"
SYN = "tests/framework/synthesis"
VIEWS = "tests/framework/views"
TREE = "tests/framework/tree"
STACK = "tests/framework/finite"
MIXED = [VIEWS + "/mixed_list.hpp", LIB + "/int_list.hpp", LIB + "/unique_int.hpp"]
# All transitive translation inputs in native order. Keep generated Program local to erase.
NATIVE = {
    "StackHeader": ("BitStack.header", [STACK + "/stack.hpp"], ["--library", "--declarations"]),
    "StackProgram": ("BitStack.program", [STACK + "/client.cpp", STACK + "/stack.hpp"],
                     ["--link", STACK + "/stack.hpp", "--declarations"]),
    "Program": ("Erase.program", ["tests/framework/erase.cpp"], []),
    "StrideSource": ("Theseus.Tests.StrideSource.program", [SYN + "/PropagationStride.hpp"],
                     ["--library", "--declarations"]),
    "RecurrenceSource": ("Theseus.Tests.RecurrenceSource.program",
                         [SYN + "/Recurrence.hpp", LIB + "/int_list.hpp"],
                         ["--library", "--include", LIB, "--declarations"]),
    "MixedHeader": ("Theseus.Tests.MixedSource.header", MIXED,
                    ["--library", "--include", LIB, "--declarations"]),
    "MixedSource": ("Theseus.Tests.MixedSource.program", [VIEWS + "/mixed_list.cpp", *MIXED],
                    ["--link", MIXED[0], "--include", LIB, "--declarations"]),
    "TreeLibrary": ("Theseus.Tests.TreeInput.library", [TREE + "/tree.hpp"],
                    ["--library", "--declarations"]),
    **{mod: ("Theseus.Tests.TreeInput." + name, [TREE + "/" + src, TREE + "/tree.hpp"],
             ["--link", TREE + "/tree.hpp", "--declarations"])
       for mod, name, src in (("TreeProgram", "program", "tree.cpp"),
                              ("TreeShared", "shared", "shared.cpp"))},
}
PREBUILT = ".lake/build/lib/lean"
BINARY = ".lake/build/bin/theseus"
INSPECTOR = "scripts/ReplayInventory.lean"
HASHES = "verification/deterministic/development/SupportHashes.lean"
TOOLS = [str(path.relative_to(ROOT)) for path in sorted(HERE.glob("*.py"))] + [
    INSPECTOR, HASHES, "scripts/framework_replay.py", "verification/continuation/predecessor.py",
    "verification/continuation/checkpoints.py", "lakefile.toml", "lake-manifest.json",
    "lean-toolchain"]
EXTERNAL = {"Init", "Std", "Lean", "Iris", "Qq", "Batteries", "Lake"}
NAME = r"[a-zA-Z_][a-zA-Z_0-9]*(?:\.[a-zA-Z_][a-zA-Z_0-9]*)*"


def obj(name):
    return name.replace(".", "/") + ".olean"


def source(name):
    if name in NATIVE:
        return "@translations", name + ".lean"
    if name in FLAT:
        return FLAT[name], FLAT[name] + "/" + name + ".lean"
    require(name.startswith("Theseus.") or name in SUPPORT, f"unregistered import {name}")
    return ".", name.replace(".", "/") + ".lean"


def imports(name, path):
    if name in NATIVE:
        return ["Theseus.Syntax" if name == "Program" else "Theseus.Declarations"]
    # Current project headers have one literal import per line. Confirm the
    # graph independently from compiled objects before requesting replay.
    text = (ROOT / path).read_text()
    found = re.findall(r"^import (" + NAME + r")[ \t]*$", text, re.M)
    require(len(found) == len(set(found)), f"duplicate import in {path}")
    return found


def interfaces(label, graph, order):
    """Freeze the public stack cut before admitting any provider object."""
    if label != "finite":
        return
    require(order.index("StackClient") < order.index("StackHeader")
            and order.index("StackClient") < order.index("StackProvider"),
            "stack provider exposed before its open client")
    for start, blocked in (
        ("StackClient", {"StackHeader", "StackProvider", "StackWitness", "StackLink"}),
        ("StackProvider", {"StackClient", "StackProgram", "StackWitness", "StackLink"}),
        ("StackWitness", {"StackHeader", "StackClient", "StackProvider", "StackLink"}),
    ):
        pending, seen = [start], set()
        while pending:
            name = pending.pop()
            require(name not in blocked, f"{start} unexpectedly imports {name}")
            if name in graph and name not in seen:
                seen.add(name)
                pending.extend(graph[name]["imports"])


def case(label):
    require(label in CASES, f"unknown development case {label}")
    graph, order, generated, active = {}, [], {}, set()

    def visit(name):
        if name in graph or name.split(".")[0] in EXTERNAL:
            return
        require(name not in active, f"cyclic import at {name}")
        active.add(name)
        base, path = source(name)
        deps = imports(name, path)
        for dep in deps:
            visit(dep)
        local = name in NATIVE or name in FLAT or name in SUPPORT or (
            name.startswith("Theseus.Framework.") and name.split(".")[-1] in ENGINES)
        # Never supply an old consumer of a freshly rebuilt project module.
        local = local or any(graph.get(d, {}).get("compile") for d in deps)
        if name in NATIVE:
            definition, files, flags = NATIVE[name]
            # Editing a trial must not change the input recipe for its successors.
            generated[name] = dict(definition=definition, files=list(files), flags=list(flags))
        graph[name] = dict(base=base, path=path, imports=deps, compile=local)
        if local:
            order.append(name)
        active.remove(name)

    visit(CASES[label])
    interfaces(label, graph, order)
    return dict(root=CASES[label], order=order, graph=graph, native=generated)


def inventory():
    require(len(FLAT) == sum(len(names.split()) for names in TESTS.values())
            and not set(FLAT).intersection(NATIVE), "ambiguous flat module registration")
    out = {label: case(label) for label in PLAN}
    covered = {name for plan in out.values() for name in plan["order"]}
    expected = set(FLAT) | set(NATIVE) | set(SUPPORT) | {"Theseus.Framework." + m for m in ENGINES}
    require(expected <= covered, f"unreachable registered modules {sorted(expected-covered)}")
    for group in ("views", "tree", "synthesis", "finite"):
        files = {p.stem for p in (ROOT / "tests/framework" / group).glob("*.lean")}
        known = set(TESTS[group].split()) | set(PHASE_ONLY.get(group, "").split())
        require(files == known, f"missing or unregistered {group} modules {sorted(files ^ known)}")
    return out


def manifest(labels):
    require(len(labels) == len(set(labels)) and labels, "duplicate or empty case selection")
    plans = {name: case(name) for name in labels}
    files = set(TOOLS)
    for plan in plans.values():
        files.update(data["path"] for name, data in plan["graph"].items() if name not in NATIVE)
        files.update(path for spec in plan["native"].values() for path in spec["files"])
    pins = {p: digest(canonical(ROOT / p)) for p in sorted(files)}
    return dict(schema=SCHEMA, revision=key(pins), files=pins, selection=labels,
                complete=labels == list(PLAN), cases=plans)
