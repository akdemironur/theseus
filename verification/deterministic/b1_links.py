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
    "SeriesAudit": ("SeriesProgram SeriesPublic SeriesCaller SeriesStep SeriesInstall SeriesLink "
                    "SeriesHistory SeriesManual SeriesNumeric SeriesAssisted SeriesSchedule "
                    "SeriesPhysical SeriesEffect SeriesWitness"),
    "StrideAudit": ("StrideProgram StridePublic StrideCaller StrideInstall StrideLink StrideHistory "
                    "StrideManual StrideNumeric StrideAssisted StrideSchedule StridePhysical "
                    "StrideEffect StrideWitness"),
    "TurnAudit": "TurnTrace TurnOperation TurnNumeric TurnPhysical TurnAssisted",
    "EraseAudit": "EraseFold EraseSchedule EraseNumeric ErasePhysical EraseAssisted",
    "ReturnedAudit": "TraceBuffer TraceRule EraseReturned ReturnedCells",
    "ScanControl": "ScanInstall",
    "ScanAudit": ("ScanInstall ScanProgram ScanPublic ScanCaller ScanHistory ScanManual ScanHelper "
                  "ScanTrace ScanLink ScanNumeric ScanAssisted ScanFrame ScanWitness"),
    "ChecksumControl": "ChecksumSplit",
    "ChecksumAudit": ("ChecksumProgram ChecksumPublic ChecksumClient ChecksumCaller ChecksumWitness "
                      "ChecksumEntry ChecksumLinked ChecksumTraversal ChecksumLaw ChecksumInvoke ChecksumLink "
                      "ChecksumNumeric ChecksumAssisted ChecksumFrame ChecksumEffects TurnTrace"),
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
STRIDE = "StrideProgram"
STRIDE_INPUT = DIRECTORY + "/progress.cpp"
STRIDE_HEADER = "tests/framework/synthesis/PropagationStride.hpp"
STRIDE_SOURCE = "b960ad4881ca98eca7929d9c39821a8ed7633eee47ad475a184e0b4a23f53de5"
STRIDE_HPIN = "a7b40aca2d416a572095d0583a1cc13975bb8262a5c9d7346e17a06071c20be5"
STRIDE_NATIVE = "088ed10821ab1b536fa40708d03958b0d810f3791c3b6ea73bfc0e4c60dc88af"
SERIES = "SeriesProgram"
SERIES_INPUT = DIRECTORY + "/series.cpp"
SERIES_SOURCE = "a70a033051b9ab49a5de3259dd5f0eada90b423cbdfdd42183308ee803357dcf"
SERIES_NATIVE = "c32dc76272a416329b8e6289865f12e852da82f0d671ca49c51fab837b72cdcd"


# The checksum fixture uses a dedicated caller working directory. A single
# visibility change permits the ordinary free call against an IntList head.
# Both original library units stay untouched. See b1_linked_infer.steps.
CHECKSUM = "ChecksumProgram"
CHECKSUM_INPUT = DIRECTORY + "/checksum.cpp"
CHECKSUM_HEADER = "tests/framework/synthesis/Recurrence.hpp"
INT_LIST = "examples/library/int_list.hpp"
CHECKSUM_NATIVE = "d6d05368e39c851860bf969370d6094228a5806d56ce1fbb52eb43eb639f93ab"


def checksum_unit():
    return dict(definition="Theseus.Tests.SumInput.program",
                files=[CHECKSUM_INPUT, CHECKSUM_HEADER, INT_LIST],
                flags=["--link", CHECKSUM_HEADER, "--include", "tests/framework/synthesis",
                       "--include", "examples/library"])


def checksum_overlay():
    """Reviewed original bytes and one public access specifier in the private copy."""
    import hashlib
    wanted = {
        CHECKSUM_INPUT:  "ffc89ec69a1518628618dc8743d9e5b507ecb2a709147c724e1d035b92840de7",
        CHECKSUM_HEADER: "e12715718d1ffa94657764ba712793901f6fe343b27d4e5e51f508c30d8f397a",
        INT_LIST:        "8212f0bde2481578f62c717128abb847d759441b0be8ac204c83f10e4a271cca",
        "lean-toolchain":"8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    }
    require(len(wanted) == 4, "duplicate checksum input")
    data = {p: (c.ROOT/p).read_bytes() for p in wanted}
    same({p: hashlib.sha256(v).hexdigest() for p,v in data.items()}, wanted, "checksum source bytes")
    marker = b"class IntList {\n"
    same(data[INT_LIST].count(marker), 1, "checksum list access")
    data[INT_LIST] = data[INT_LIST].replace(marker, b"class IntList { public:\n")
    same(hashlib.sha256(data[INT_LIST]).hexdigest(),
         "3934b73905b384deb6490ad5fac7f0b043334ab559b8fcbb9a4fa2f1d9c73bb7", "checksum overlay")
    data["lakefile.toml"] = b'name = "checksum"\n'
    data["lake-manifest.json"] = (b'{"version":"1.2.0","name":"checksum","packagesDir":".lake/packages",'
                                  b'"packages":[],"lakeDir":".lake"}\n')
    return data


def stride_unit():
    return dict(definition="Theseus.Tests.StrideInput.program", files=[STRIDE_INPUT, STRIDE_HEADER],
                flags=["--link", STRIDE_HEADER, "--include", "tests/framework/synthesis"])


def series_unit():
    # The by-value caller uses the unchanged public headers directly.
    return dict(definition="Theseus.Tests.SeriesInput.program", files=[SERIES_INPUT, CHECKSUM_HEADER, INT_LIST],
                flags=["--link", CHECKSUM_HEADER, "--include", "tests/framework/synthesis",
                       "--include", "examples/library"])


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
        if name in {SCAN, STRIDE, SERIES, CHECKSUM}:
            graph[name] = dict(base="@translations", path=name+".lean", imports=["Theseus.Syntax"], compile=True)
            native[name] = {SCAN:scan_unit, STRIDE:stride_unit, SERIES:series_unit, CHECKSUM:checksum_unit}[name]()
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
    if CHECKSUM in seen:
        same(native[CHECKSUM], checksum_unit(), "checksum import recipe")
        same(graph[CHECKSUM], dict(base="@translations", path=CHECKSUM+".lean",
                                   imports=["Theseus.Syntax"], compile=True), "checksum translation module")
        if "ChecksumWitness" in seen:
            same(graph["ChecksumWitness"]["imports"], [CHECKSUM, "Theseus.Library.Execution"], "witness imports")
        if "ChecksumCaller" in seen:
            same(graph["ChecksumCaller"]["imports"], ["ChecksumClient", CHECKSUM], "open checksum imports")
            same(graph["ChecksumClient"]["imports"], ["ChecksumPublic"], "checksum client imports")
            same(graph["ChecksumPublic"]["imports"], ["Theseus.Library.IntList.ClientPop",
                 "Theseus.Library.IntList.View", "Theseus.Logic.Changes"], "checksum loan imports")
            if root == "ChecksumCaller":
                same(sorted(seen & LOCAL), sorted([CHECKSUM, "ChecksumPublic", "ChecksumClient", root]),
                     "checksum install before client")
                require("Theseus.Library.IntList.Implementation" not in seen, "list implementation in caller")
            else:
                first = restrict("ChecksumCaller", graph, native)["order"]
                order = first + [m for m in order if m not in first]
            if "ChecksumWitness" in seen:
                require(order.index("ChecksumCaller") < order.index("ChecksumWitness"), "witness before client")
    for name, unit in ((STRIDE,stride_unit), (SERIES,series_unit)):
        if name not in seen:
            continue
        stem = name.removesuffix("Program")
        caller, public, witness = stem+"Caller", stem+"Public", stem+"Witness"
        same(native[name], unit(), stem+" import recipe")
        same(graph[name], dict(base="@translations", path=name+".lean",
                               imports=["Theseus.Syntax"], compile=True), stem+" translation module")
        if witness in seen:
            same(graph[witness]["imports"], [name,"Theseus.Library.Execution"], "witness imports")
        if caller in seen:
            same(graph[caller]["imports"], [public,name,"Theseus.Logic.CheckedBatch","Theseus.Logic.ReturnRules"],
                 stem+" open caller imports")
            same(graph[public]["imports"], ["Theseus.Logic.Invocation","Theseus.Logic.Changes"],
                 stem+" interface imports")
            if root == caller:
                same(sorted(seen & LOCAL), sorted([name,public,caller]), "provider exposed")
            else:
                first = restrict(caller,graph,native)["order"]
                order = first + [m for m in order if m not in first]
            if witness in seen:
                require(order.index(caller) < order.index(witness), "witness before client")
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
    if STRIDE in job["native"]:
        same(c.digest(c.ROOT / STRIDE_INPUT), STRIDE_SOURCE, "stride source")
        same(c.digest(c.ROOT / STRIDE_HEADER), STRIDE_HPIN, "stride header")
    if SERIES in job["native"]:
        same(c.digest(c.ROOT / SERIES_INPUT), SERIES_SOURCE, "series source")
        same(c.digest(c.ROOT / CHECKSUM_HEADER),
             "e12715718d1ffa94657764ba712793901f6fe343b27d4e5e51f508c30d8f397a", "series header")
        same(c.digest(c.ROOT / INT_LIST),
             "8212f0bde2481578f62c717128abb847d759441b0be8ac204c83f10e4a271cca", "series transitive header")
    if CHECKSUM in job["graph"]:
        checksum_overlay()
        files.update([*checksum_unit()["files"], "lean-toolchain"])
    for name, item in job["graph"].items():
        if name == CHECKSUM:
            continue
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
