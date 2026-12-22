"""Closed public import graphs for inference results. No arm or timing credit."""
from pathlib import Path
import sys

BASE = "verification/deterministic/"
sys.path.insert(0, str(Path(__file__).resolve().parent))
from development import phases
from predecessor import require, same

c = phases.c
DIRECTORY = "tests/framework/synthesis/links"
PUBLIC = ("templates", "remove-inference", "chain-compare", "erase-helper", "physical-scan")
WITNESS = "Theseus.Library.IntList.Witness"
DYNAMIC = {"Theseus.Library.Dynamic.EventWitness", "Theseus.Library.Dynamic.Events"}
SUPPORT = {WITNESS, "PropagationControls", "tests.framework.KernelDeps", "EraseHelperControls"}
GROUPS = {
    "TurnAudit": "TurnTrace TurnOperation TurnNumeric TurnPhysical TurnAssisted",
    "EraseAudit": "EraseFold EraseSchedule EraseNumeric ErasePhysical EraseAssisted",
    "ReturnedAudit": "TraceBuffer TraceRule EraseReturned ReturnedCells",
    "ScanControl": "ScanInstall",
    "ScanAudit": ("ScanInstall ScanProgram ScanPublic ScanCaller ScanHistory ScanManual ScanHelper "
                  "ScanTrace ScanLink ScanNumeric ScanAssisted ScanFrame ScanWitness"),
    "ChecksumControl": "ChecksumSplit",
}
LOCAL = {m for root, deps in GROUPS.items() for m in [root, *deps.split()]}
SCAN_DEPS = {
    *("Theseus.Applications.SeekClient."+m for m in "Start Cleanup Exit Calls Observe Interface".split()),
    *("Theseus.Library.Search."+m for m in "ClientSyntax RangeInit RangeStorage RangeOwnership RangeExit".split()),
    *("Theseus.Framework."+m for m in "AggregateClient AggregateMode ResultGuard".split()),
}
SCAN = "ScanProgram"
CLIENT = {"ScanProgram", "ScanPublic", "ScanCaller"}
SCAN_INPUT = DIRECTORY + "/scan.cpp"
SCAN_SOURCE = "6b847f079c2d5223ca3a35b60b806dece74e2f209e8aa613a37bc012f02fe90e"
SCAN_NATIVE = "b96d493ee94c1b51a05a07a26fad90dac07616b0fc1bb2436f7d7054ef5bf17f"


def scan_unit():
    return dict(definition="Theseus.Tests.WalkInput.program",
                files=[SCAN_INPUT, "examples/library/search.hpp", "examples/library/search_selection.cpp"],
                flags=["--link", "examples/library/search.hpp", "--include", "examples/library",
                       "--instantiate", "examples/library/search_selection.cpp"])


SOURCES = {
    "Theseus.Library.IntList.Program": ["examples/library/list.cpp", "examples/library/int_list.hpp"],
    "Theseus.Library.IntList.Library": ["examples/library/int_list.hpp"],
    "Theseus.Library.Search.Library": ["examples/library/search.hpp", "examples/library/search_selection.cpp"],
    "tests.framework.partial.Library": ["tests/framework/partial/list.hpp"],
}


def support():
    graph, native = {}, {}
    for site in PUBLIC:
        with phases.register(site) as job:
            for dest, key in [(graph, "graph"), (native, "native")]:
                for name, item in job[key].items():
                    same(dest.setdefault(name, item), item, "ambiguous " + name)
    require(not LOCAL.intersection(graph), "shadowed link module")
    require(not SCAN_DEPS.intersection(graph), "ambiguous scan support")
    for name in sorted(LOCAL | {WITNESS} | DYNAMIC | SCAN_DEPS):
        if name == SCAN:
            graph[name] = dict(base="@translations", path=name+".lean", imports=["Theseus.Syntax"], compile=True)
            native[name] = scan_unit()
            continue
        if name not in LOCAL:
            base, path = c.source(name)
        else:
            base, path = DIRECTORY, f"{DIRECTORY}/{name}.lean"
        deps = c.imports(name, path)
        item = dict(base=base, path=path, imports=deps, compile=name not in DYNAMIC)
        same(graph.setdefault(name, item), item, "ambiguous source " + name)
    return graph, native


def restrict(root, graph, native):
    """Postorder by literal import order, including dependencies of the witness."""
    order, seen, active = [], set(), set()

    def visit(m):
        if m in seen or m.partition(".")[0] in c.EXTERNAL:
            return
        require(m in graph and m not in active, "missing or circular support " + m)
        active.add(m)
        for dep in graph[m]["imports"]:
            visit(dep)
            if dep in graph and graph[dep]["compile"]:
                require(graph[m]["compile"], "prebuilt consumer of rebuilt " + dep)
        active.remove(m)
        seen.add(m)
        if graph[m]["compile"]:
            order.append(m)

    visit(root)
    require(order and order[-1] == root, "missing local root")
    if SCAN in seen:
        same(native[SCAN], scan_unit(), "scan import recipe")
        same(graph[SCAN], dict(base="@translations", path="ScanProgram.lean",
                               imports=["Theseus.Syntax"], compile=True), "scan translation module")
        if "ScanWitness" in seen:
            same(graph["ScanWitness"]["imports"], [SCAN,"Theseus.Library.Execution"], "witness imports")
        if "ScanCaller" in seen:
            same(graph["ScanCaller"]["imports"], ["ScanPublic",SCAN], "open scan imports")
            same(graph["ScanPublic"]["imports"], ["Theseus.Applications.SeekClient.Interface"],
                 "loan interface imports")
            # Preserve all literal import lists. Stage the open consumer and
            # its reachable inputs before the selected operation is compiled.
            public = restrict("ScanCaller", graph, native) if root != "ScanCaller" else None
            if public:
                first = public["order"]
                order = first + [m for m in order if m not in first]
            else:
                same(sorted(seen & LOCAL), sorted(CLIENT), "scan provider visible to caller")
            if "ScanWitness" in seen:
                require(order.index("ScanCaller") < order.index("ScanWitness"), "scan witness before client")
    return dict(root=root, order=order, graph={m: graph[m] for m in sorted(seen)},
                native={m: native[m] for m in order if m in native})


def case(root):
    require(root in LOCAL | SUPPORT, "unknown inference root")
    result = restrict(root, *support())
    names = set(result["graph"])
    if root in GROUPS:
        expected = {root, *GROUPS[root].split()}
        if root == "ReturnedAudit":
            expected.update(["EraseSchedule", "EraseFold"])
        same(sorted(LOCAL & names), sorted(expected), "crossed link groups")
    if root in LOCAL:
        same(WITNESS in names, root == "TurnAudit", "misplaced list witness")
    return result


def inputs(job):
    files = set(c.TOOLS) | {BASE + p for p in ("b1_links.py", "pair/generate.py",
                                                "matrix/check.py", "matrix/plan.json")}
    if SCAN in job["native"]:
        same(c.digest(c.ROOT / SCAN_INPUT), SCAN_SOURCE, "scan source")
    for name, item in job["graph"].items():
        if name in job["native"]:
            files.update(job["native"][name]["files"])
            continue
        path = item["path"]
        files.add(path)
        if name in SOURCES:
            lines = (c.ROOT / path).read_text().splitlines()
            pairs = [line for line in lines if line.startswith("-- ") and " SHA256 " in line
                     and not line.startswith("-- Declarations ")]
            same(pairs, [f"-- {src} SHA256 {c.digest(c.ROOT / src)}" for src in SOURCES[name]],
                 "stale source " + name)
            files.update(SOURCES[name])
    return sorted(files)
