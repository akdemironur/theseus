"""Opt-in Ephyra replay of the memory-changing guard and destructive while rules."""
import argparse
from dataclasses import asdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory, mkdtemp

from proof_campaign import execute, stream
from proof_search import Search, SELECTION
from source_views import ROOT, check_axioms, digest, lean, run, setup, write

sys.path.insert(0, str(ROOT / "tests"))
import framework_while as F
sys.path.pop(0)

ARMS = ("search", "list")
NAMES = dict(search="Search", list="IntList")
HEADERS = dict(search="search", list="int_list")
SELECTED = ROOT / "Theseus/Applications/Seek/SelectedAt.lean"
RULE = "Theseus.Framework.VC.Plan.run"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def point(text, token, start=0):
    i = text.index(token, start)
    return f"{text.count(chr(10), 0, i)+1}:{i-text.rfind(chr(10), 0, i)}"


def variant(c):
    family = c.family
    header = (ROOT / f"examples/library/{HEADERS[family]}.hpp").read_text()
    # Use every search shape. A raw draw requests the same query on the
    # object cursor as well, to make the effectful guard unavoidable.
    call = c.library()
    if family == "search":
        query = Search(c.shape | 1, c.n, c.k)
        spec = query.spec()
        answer, = spec["allowed"]
        require(0 <= spec["first"] <= answer <= spec["last"] <= len(spec["inputs"]) == query.capacity
                and spec["allowed"] == call.spec()["allowed"], "invalid search probe")
        probe = query.source()
        if not call.cursor:
            probe = F.replace_once(probe, "    return int(search::cursor_index(a, r));",
                "    auto found = search::cursor_index(a, r);\n"
                "    if (found != search::pointer_index(a, r)) return 250;\n"
                "    return int(found);")
            spec["cross_check"] = call.spec()
        iterator, limit = f"pos_{c.n}", f"limit_{c.k}"
        header = re.sub(r"\b(it|end)\b", lambda m: iterator if m[1] == "it" else limit, header)
        step = f"++{iterator};"
        if c.shape & 1:
            header = header.replace(step, "{ " + step + " }")
        if c.n % 2:
            header = header.replace(" && ", " &&\n          ")
        if c.k % 2:
            header = header.replace(f") {step}", f")\n        {step}")
    else:
        spec, probe = call.spec(), call.source()
        node = f"removed_{c.n}"
        header = re.sub(r"\bnode\b", node, header)
        if c.k % 2:
            header = header.replace(
                f"head = {node}->next;", f"head =\n          {node}->next;")
        if c.shape & 1:
            header = header.replace(f"delete {node};", f"delete\n           {node};")
    header = "\n" * (1 + c.n % 3) + header.replace("\n    ", "\n" + " " * (2 + c.k % 7))
    probe = "\n" * (1 + c.k % 3) + probe
    if family == "search":
        loop = header.index("while (", header.index("unsigned cursor_index("))
        guard = (point(header, iterator, loop), point(header, "r.key", loop))
        body = (point(header, "++", loop), point(header, iterator, header.index("++", loop)))
    else:
        loop = header.index("while (", header.index("void clear("))
        guard = (point(header, "head", loop), point(header, "nullptr", loop))
        body = (point(header, "head", header.index("IntListNode*", loop)),
                point(header, node, header.index("delete", loop)))
    require(len(spec["allowed"]) == 1 and 0 <= spec["allowed"][0] <= 255 and
            spec["domain"], "outside native observation profile")
    files = {f"examples/library/{HEADERS[family]}.hpp": header, "case.cpp": probe}
    if family == "search":
        files[SELECTION] = (ROOT / SELECTION).read_text()
    return files, dict(case=asdict(c), spec=spec, guard=guard, body=body,
                       inputs={k: digest(v) for k, v in files.items()})


def prepare(folder, c, record):
    family = c.family
    local = folder / family
    (local / "examples/library").mkdir(parents=True)
    for name in (".lake", "lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        (local / name).symlink_to(ROOT / name)
    files, detail = variant(c)
    record[family] = detail
    for name, data in files.items():
        (local / name).write_text(data)
    header = next(iter(files))
    more = ["--include", "examples/library", "--instantiate", SELECTION] if family == "search" else []
    execute(local, detail["spec"]["allowed"], detail, link=["--link", header, *more], merge_equal=True)
    name = NAMES[family]
    for image, src, decl, flags in (
        ("Image", header, f"Theseus.Library.{name}.library", ["--library"]),
        ("Use", "case.cpp", f"Probe.{family}", ["--link", header]),
    ):
        mod = name + image
        cmd = [os.environ["THESEUS"], "import", src, mod + ".lean", "--name", decl, *flags, *more]
        run(local, record, "write" + mod, *cmd, "--write")
        dst = local / (mod + ".lean")
        saved = dst.read_bytes()
        run(local, record, "fresh" + mod, *cmd)
        require(saved == dst.read_bytes() and
                all(h.encode() in saved for f, h in detail["inputs"].items()
                    if f != "case.cpp" or image == "Use"), "stale imported input")
        shutil.copyfile(dst, folder / dst.name)
        lean(folder, record, mod)


def symbols():
    return F.replace_once(SELECTED.read_text(), "import Theseus.Library.Search.Library",
                          "import SearchImage")


def proofs(selection):
    scan = (F.FIX / "WhileSearch.lean").read_text()
    scan = F.replace_once(scan, "import Theseus.Applications.Seek.Selected", "import ScanSymbols")
    scan = F.replace_once(scan, "abbrev D := Selection.int4.template",
                          "local instance : Labels := locations .int4\nabbrev D := Selection.int4.template")
    scan = scan.replace(".int4", "." + selection)
    drain = (F.FIX / "WhileDrain.lean").read_text()
    drain = F.replace_once(drain, "import Theseus.Library.IntList.Library", "import IntListImage")
    return scan, drain


def missing(scan):
    start = scan.index('  cpp_replay "while.progress"')
    return scan[:start] + scan[scan.index('  cpp_replay "while.result"', start):]


def verify(folder, record):
    selection = record["search"]["spec"]["selection"]
    scan, drain = proofs(selection)
    lean(folder, record, "ScanSymbols", symbols())
    first = F.reject(folder, record, "MissingRank", missing(scan), "progress", "rank")
    second = F.reject(folder, record, "ReplayRank", missing(scan), "progress", "rank", first["id"])
    require(first == second and first["id"] == "while.progress", "rank replay drift")
    for family, module, proof in (("search", "WhileSearch", scan), ("list", "WhileDrain", drain)):
        F.positive(folder, record, module, proof, HEADERS[family], record[family]["guard"],
                   record[family]["body"])


def trial(folder, pair, record):
    for name in (".lake", "lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        (folder / name).symlink_to(ROOT / name)
    for c in pair:
        prepare(folder, c, record)
    verify(folder, record)
    close(folder, record)


def concrete(selection):
    return """import WhileSearch
import Theseus.Applications.Seek.CursorOps

namespace WhileSearch
open Theseus Framework Framework.VC Logic Logic.Indexed Library Library.Search
open Applications.Seek Applications.Seek.Operations

set_option maxRecDepth 8192
theorem concrete {w : Window D} {m : Memory} {xs : List Int} {k : Code} {vs : Stack}
    (data : Suffix w m w.first xs)
    (space : m.blocks.size + Mode.room .object xs.length ≤ 2^31)
    (phase : Object.Ordinary k) :
    Traversal library site.statement (Objects.active w locs m w.first) k vs
      (answer w.key (w.first,xs)) (tests w.key xs) (fun a _ => Suffix w m a.1 a.2)
      (release w m (Objects.active w locs m)) := by
  have room : m.blocks.size + 4 ≤ 2^31 := by
    simp only [Mode.room,Mode.width,Mode.extra] at space
    omega
  letI := locations .int4
  have checked := selectedAt .int4
  exact scan (Objects.dictionary checked Selection.int4.layout data.toInputs
    (checked.shape.locals .object) room) data space phase

end WhileSearch
""".replace(".int4", "." + selection)


def witness(search, linked):
    return f"""import SearchUse
import IntListUse
import Theseus.Library.Execution
namespace Probe
open Theseus
set_option maxRecDepth 32768
theorem cursor : OutcomeOf search (.normal {search}) :=
  Library.Execution.witness 2000 (by decide +kernel)
theorem erased : OutcomeOf list (.normal {linked}) :=
  Library.Execution.witness 2000 (by decide +kernel)
end Probe
"""


def audit():
    code = F.audit().replace("import Lean", """import Concrete
import Witness
import Theseus.Header
import Lean""")
    code = F.replace_once(code, 'set_option maxHeartbeats 25000000', """set_option maxHeartbeats 25000000
set_option maxRecDepth 32768
namespace Probe
theorem scanned : Header.Linked Library.Search.library search := by
  constructor <;> first | rfl | decide
theorem drained : Header.Linked Library.IntList.library list := by
  constructor <;> first | rfl | decide
end Probe""")
    code = F.replace_once(code, "  let selected :=", """  let removed := [`Theseus.Library.Search.Library,`Theseus.Library.IntList.Library,
    `Theseus.Applications.Seek.Selected,`Theseus.Applications.Seek.SelectedAt]
  importBarrier [`WhileSearch,`WhileDrain,`Concrete] (removed ++ [`Witness,`SearchUse,`IntListUse])
  importBarrier [`Witness] (removed ++ [`WhileSearch,`WhileDrain,`ScanSymbols,`SearchImage,`IntListImage])
  let selected :=""")
    code = F.replace_once(code, "[`WhileSearch,`WhileDrain,`Theseus.Framework.WhileVC]",
                         "[`WhileSearch,`WhileDrain,`ScanSymbols,`Concrete,`Theseus.Framework.WhileVC]")
    code = F.replace_once(code, '  audit "scan"', """  audit "instantiation" [``WhileSearch.concrete] (ban ++ [`Theseus.Applications.Seek.Objects.dispatch])
    (core ++ [``WhileSearch.scan,``Applications.Seek.selectedAt,``Applications.Seek.Objects.dictionary])
  audit "cursor linkage" [``Probe.scanned] ban [``Probe.search,``Library.Search.library,``Header.Linked]
  audit "list linkage" [``Probe.drained] ban [``Probe.list,``Library.IntList.library,``Header.Linked]
  audit "cursor run" [``Probe.cursor] [``WhileSearch.scan,``VerifiedMain] [``Probe.search,``initial_sound]
  audit "list run" [``Probe.erased] [``WhileDrain.clear,``VerifiedMain] [``Probe.list,``initial_sound]
  audit "scan" """.rstrip())
    return code.replace("#print axioms scan", "#print axioms scan\n#print axioms concrete") + """
namespace Probe
#print axioms scanned
#print axioms drained
#print axioms cursor
#print axioms erased
end Probe
"""


def close(folder, record):
    for mod, src in [("Concrete", concrete(record["search"]["spec"]["selection"])),
                     ("Witness", witness(*(record[f]["spec"]["allowed"][0] for f in ARMS)))]:
        F.screen(src)
        lean(folder, record, mod, src)
    code = audit()
    out = lean(folder, record, "Check", code)
    record["audits"] = reports(code, out)


def reports(code, out):
    counts = {}
    for ns, amount in (("Theseus", 1), ("WhileSearch", 2), ("WhileDrain", 1), ("Probe", 4)):
        body = code.rsplit("namespace " + ns + "\n", 1)[1].split("end " + ns)[0]
        result = "\n".join(line for line in out.splitlines() if line.startswith("'" + ns + "."))
        n = check_axioms(body, result, ns)
        require(n == amount, "missing while-loop audit")
        counts[ns] = n
    return counts


def settings():
    return dict(seed=int(os.getenv("EPHYRA_SEED", "84025101")),
                tests=int(os.getenv("EPHYRA_TESTS", "1")),
                replay=os.getenv("EPHYRA_REPLAY"))


def plan(config, regressions):
    seed, tests, replay = (config[k] for k in ("seed", "tests", "replay"))
    require(0 < seed < 2**64 and tests >= 0 and (tests or replay), "empty or invalid seed")
    labels = [("draw", f"{seed}:{i}") for i in range(tests)]
    env = {k: v for k, v in os.environ.items() if not k.startswith("EPHYRA_")}
    env.update(EPHYRA_SEED=str(seed), EPHYRA_TESTS=str(tests),
               EPHYRA_REGRESSIONS_DIR=str(regressions))
    if replay:
        require(re.fullmatch(r"[1-9][0-9]*:[0-9]+", replay), "invalid replay key")
        env.update(EPHYRA_REPLAY=replay)
        labels.insert(0, ("replay", replay))
    require(len(set(p for _, p in labels)) == len(labels), "duplicate Ephyra point")
    arms = [stream("draw", family, env=env) for family in ARMS]
    return [(kind, point, tuple(cases)) for (kind, point), *cases in zip(labels, *arms, strict=True)]


MODULES = ("SearchImage", "SearchUse", "IntListImage", "IntListUse", "ScanSymbols",
           "WhileSearch", "WhileDrain", "Concrete", "Witness", "Check")
CONTROLS = ("MissingRank", "ReplayRank")


def hashes(folder):
    return {p.name: sha256(p.read_bytes()).hexdigest() for ext in ("lean", "olean")
            for p in folder.glob("*." + ext)}


def totals(rows):
    n = len(rows)
    return dict(pairs=n, programs=2*n, native=8*n, audited=8*n, modules=len(MODULES)*n,
                controls=len(CONTROLS)*n, generated=32*n, initial=6*n, assisted=26*n)


def campaign(work):
    os.environ.setdefault("CLANGXX", "clang++-22")
    setup(work)
    regression = Path(os.getenv("EPHYRA_REGRESSIONS_DIR", work / "regressions")).resolve()
    regression.mkdir(parents=True, exist_ok=True)
    require(not any(regression.iterdir()), "use a new EPHYRA_REGRESSIONS_DIR")
    config = settings()
    rows = plan(config, regression)
    write(work / "settings.json", config)
    ledger = []
    for i, (kind, key, pair) in enumerate(rows):
        name = f"pair-{i:04d}"
        folder = work / name
        folder.mkdir()
        record = dict(kind=kind, key=key)
        print(name, kind, key, *pair, flush=True)
        try:
            trial(folder, pair, record)
            record["artifacts"] = hashes(folder)
        finally:
            write(folder / "record.json", record)
        ledger.append(dict(name=name, kind=kind, key=key,
                           record=digest((folder / "record.json").read_text())))
    write(work / "summary.json", dict(rows=ledger, **totals(rows)))


def transcript(row, cmd, status=0):
    require(row["cmd"] == list(map(str, cmd)) and row["status"] == status
            and row["wall_s"] > 0 and not row["stderr"], "unexpected command or diagnostic")
    return row["stdout"]


def check_arm(folder, record, c):
    family, name = c.family, NAMES[c.family]
    files, detail = variant(c)
    for src, data in files.items():
        require((folder / family / src).read_bytes() == data.encode(), "source bytes changed")
    answer, = detail["spec"]["allowed"]
    expected = f"ok {answer}\n"
    detail.update(fixed=expected, native=[answer]*4, search_status=0,
                  search="complete\n" + expected, coalesced=True, diagnostics="", fuel=2000, nodes=500000)
    if family == "list":
        trace = record[family]["allocations"]
        *events, end = trace.splitlines()
        require(end == "allocation boundary 0", "live node at program exit")
        ids = []
        for event, (op, key) in zip(events, detail["spec"]["inventory"], strict=True):
            match = re.fullmatch(rf"allocation {op} ([1-9][0-9]*) single 1", event)
            require(match is not None, "wrong allocation action or extent")
            if op == "acquire":
                require(match[1] not in ids, "reused node identity")
                ids.append(match[1])
            require(match[1] == ids[key], "wrong node reclaimed")
        detail["allocations"] = trace
    require(json.dumps(detail, sort_keys=True) == json.dumps(record[family], sort_keys=True),
            "mismatched draw, oracle or observations")
    header = next(iter(files))
    flags = ["--include", "examples/library", "--instantiate", SELECTION] if family == "search" else []
    for image, src, decl, opts in (("Image", header, f"Theseus.Library.{name}.library", ["--library"]),
                                   ("Use", "case.cpp", f"Probe.{family}", ["--link", header])):
        mod = name + image
        dest = mod + ".lean"
        data = (folder / dest).read_bytes()
        require((folder / family / dest).read_bytes() == data and
                all(h.encode() in data for f, h in detail["inputs"].items()
                    if image == "Use" or f != "case.cpp"), "wrong import or content hash")
        for key, extra in (("write", ["--write"]), ("fresh", [])):
            cmd = [folder.parent / "theseus", "import", src, dest, "--name", decl, *opts, *flags, *extra]
            out = transcript(record["commands"][key + mod], cmd)
            require(out == f"Checked {src} as {decl} in {dest}\n", "unexpected import report")


def negative_source(scan, replay):
    src = F.replace_once(missing(scan), "  cpp_report\n", "")
    action = ('  cpp_replay "while.progress" => skip\n  cpp_goal "while.progress"\n'
              '  cpp_report "while.progress"') if replay else "  cpp_report"
    return F.replace_once(src, "\nend WhileSearch", "\n" + action + "\nend WhileSearch")


def check_goals(log, record, mod, family):
    rows = F.messages(log)
    generated, = [row for row in rows if "generated" in row]
    summary, = [row for row in rows if row.get("schema") == 1]
    require(generated["rule"] == RULE and generated["generated"] == 16, "missing general while rule")
    proof = [row for row in rows if "attempt" in row]
    for attempt, label, kind in zip(proof, F.LABELS, F.KINDS, strict=True):
        require(attempt == dict(attempt=f"while.{label}", rule=RULE,
                **{"class": kind}, closed=label in ("phase", "initialValue", "initialCost")),
                "initial or assisted result changed")
    guard, body = record[family]["guard"], record[family]["body"]
    if mod in CONTROLS:
        errors = [s for s in log.splitlines() if "error" in s]
        require(len(errors) == 1 and errors[0].endswith("error: unsolved goals"),
                "expected exactly one unsolved goal")
        row, = summary["obligations"]
        require(summary["remaining"] == 1 and row == record["rejected"][mod]
                and ".rank b < " in row["goal"] and row["goal"].endswith(".rank a"),
                "missing decrease obligation")
        labels, kinds = ["progress"], ["progress"]
    else:
        require(summary["remaining"] == 16 and
                record[mod] == dict(attempted=16, closed=3, assisted=13), "VC accounting changed")
        labels, kinds = F.LABELS, F.KINDS
    for goal, label, kind in zip(summary["obligations"], labels, kinds, strict=True):
        begin, end = ((guard[0], body[1]) if label in F.LABELS[:6] else
                      guard if label in ("guard", "exit", "cleanup", "finalCost") else body)
        path = f"examples/library/{HEADERS[family]}.hpp:"
        require(goal["id"] == f"while.{label}" and goal["class"] == kind and goal["rule"] == RULE
                and goal["goal"] and goal["assumptions"] and goal["required"] and
                goal["span"] == dict(first=path + begin, last=path + end) and
                all(s in goal["resources"] for s in ("remaining slots", "footprint")),
                "stale span or incomplete VC")


def check_pair(folder, record, pair):
    names = [*MODULES, *CONTROLS]
    cmds = [*names, *(action + mod for action in ("write", "fresh") for mod in MODULES[:4])]
    require(set(record["commands"]) == set(cmds) and record["stage"] == "Check", "command inventory")
    require(record["artifacts"] == hashes(folder) and set(record["artifacts"]) ==
            {*(m + ".lean" for m in names), *(m + ".olean" for m in MODULES)}, "artifact inventory")
    for c in pair:
        check_arm(folder, record, c)
    selection = record["search"]["spec"]["selection"]
    scan, drain = proofs(selection)
    sources = dict(ScanSymbols=symbols(), WhileSearch=scan, WhileDrain=drain, Check=audit(),
                   Concrete=concrete(selection), MissingRank=negative_source(scan, False),
                   ReplayRank=negative_source(scan, True),
                   Witness=witness(*(record[f]["spec"]["allowed"][0] for f in ARMS)))
    for mod in names:
        src, dst = folder / (mod + ".lean"), folder / (mod + ".olean")
        row = record["commands"][mod]
        cmd = ["lake", "env", "lean", "-j1", "-DmaxHeartbeats=25000000", "-R", folder, "-o", dst, src]
        out = transcript(row, cmd, int(mod in CONTROLS))
        if mod in sources:
            require(src.read_bytes() == sources[mod].encode(), "wrong proof text")
        if mod in MODULES:
            require(row["olean_bytes"] == dst.stat().st_size > 0 and "error:" not in out, "missing proof")
        if mod in ("WhileSearch", "WhileDrain", *CONTROLS):
            check_goals(out, record, mod, "list" if mod == "WhileDrain" else "search")
        if mod == "Check":
            require(record["audits"] == reports(sources[mod], out), "audit inventory changed")
    require(set(record["rejected"]) == set(CONTROLS)
            and record["rejected"][CONTROLS[0]] == record["rejected"][CONTROLS[1]], "replay drift")


def validate(work, expected=None):
    work = Path(work).resolve()
    config = json.loads((work / "settings.json").read_text())
    require(expected is None or config == expected, "wrong Ephyra batch")
    with TemporaryDirectory() as regression:
        rows = plan(config, regression)
    names = [f"pair-{i:04d}" for i in range(len(rows))]
    require(sorted(p.name for p in work.glob("pair-*")) == names, "missing or extra point")
    ledger = []
    for name, (kind, point, pair) in zip(names, rows, strict=True):
        folder = work / name
        text = (folder / "record.json").read_text()
        record = json.loads(text)
        require((record["kind"], record["key"]) == (kind, point), "wrong replay or draw")
        check_pair(folder, record, pair)
        ledger.append(dict(name=name, kind=kind, key=point, record=digest(text)))
    summary = dict(rows=ledger, **totals(rows))
    require(summary == json.loads((work / "summary.json").read_text()), "stale ledger")
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, help="a new directory for evidence")
    mode.add_argument("--report", type=Path, help="check a saved batch against the Ephyra selectors")
    args = parser.parse_args()
    if args.report:
        dest = args.report
    else:
        dest = args.output.resolve() if args.output else Path(mkdtemp(prefix="while-vcs-"))
        if args.output:
            dest.mkdir()
        print(dest, flush=True)
        campaign(dest)
    print(json.dumps(validate(dest, settings()), sort_keys=True))
