"""Opt-in integer-local and owner composition checks using the source_views generator."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
from tempfile import mkdtemp, TemporaryDirectory
from time import monotonic

from comparison_validation import observations, read, regenerate, require, same, successful_lean, versions
from proof_campaign import ROOT, checked, check_axioms, execute, lean, screen, translate
from source_views import Case, digest, run, setup, stream, write

SUPPORT = ROOT / ".lake/build/lib/lean"
HEADERS = {"list": "examples/library/int_list.hpp", "unique": "examples/library/unique_int.hpp"}
EDGES = (Case(0, 0, 1, 0, 0), Case(3, 3, 2, 31, 78))
MODULES = ("Program", "Open", "Link", "Witness", "Audit")


def prediction(c, family):
    """No mutation to either scalar. No lookup succeeds on an empty owner.
    A push on an initially empty list leaves a single node until scope exit.
    """
    if family not in HEADERS or not all(0 <= x < limit for x, limit in
                                       zip(c, (4, 4, 3, 32, 79), strict=True)):
        raise ValueError("ineligible input")
    node = family == "list"
    answer = (17 if node else 1) + c.n
    if not (0 < answer <= 95 < 120+c.n < 249 and c.n+50 < 2**31):
        raise ValueError("bad input range")
    return dict(allowed=[answer], inventory=[["acquire", 0], ["release", 0]] if node else [],
                successful_allocation=node, precheck=bool(c.scopes & 2),
                steps_in_final_guard=2 if c.call == 1 else 1)


def source(c, family, returns=False):
    lists = family == "list"
    name = ("items" if lists else "holder") + str(c.style)
    result = f"score{c.style}"
    scalar = f"int {result} = {c.n + (17 if lists else 1)};"
    owner = ("IntList " if lists else "UniqueInt ") + name + ";"
    spare = f"int backup{c.style} = {120+c.n};"
    lines = [scalar, owner] if c.order >= 2 else [owner, scalar]
    if c.order & 1:
        lines.insert(1, spare)
    test = f"{name}.empty()" if lists else f"{name}.get() != nullptr"
    if c.scopes & 2:
        check = "!" + test if lists else test
        lines.append(f"if ({check}) return 249;")
    if lists:
        lines.append(f"{name}.push_front({c.n+50});")
    cond = (test, f"({test}) || ({test})", f"({test}) && ({test})")[c.call]
    if c.scopes & 1:
        cond = f"!(!({cond}))"
    if returns and c.order >= 2:
        lines.extend([f"if (!({cond})) return {result};", "return 250;"])
    else:
        value = str(c.n + (17 if lists else 1)) if returns else result
        lines.extend([f"if ({cond}) return 250;", f"return {value};"])
    spaces = " " * (1 + c.style % 5)
    gap = "\n" * (1 + c.style // 8)
    body = "\n".join(spaces + line for line in lines)
    return f'#include "{HEADERS[family]}"{gap}int main() {{\n{body}\n}}\n'


def render(c, family, spec):
    if not spec.get("series"):
        return source(c, family, "return_form" in spec)
    # Discarded observer calls exercise both sides of the mutation.
    name = f"queue{c.style}"
    actions = [f"{name}.empty();"] * c.order
    actions += [f"{name}.push_front({c.n + 50});"]
    actions += [f"{name}.empty();"] * (c.scopes + c.call)
    actions += [f"if ({name}.empty()) return 250;", f"return {17+c.n};"]
    lines = [f"IntList {name};", *actions]
    body = "\n".join(" " * (1 + c.style % 5) + line for line in lines)
    return f'#include "{HEADERS[family]}"\nint main() {{\n{body}\n}}\n'


def planned(kind, point, c, family, returns=False, series=False):
    spec = prediction(c, family)
    if returns:
        spec["return_form"] = "outer" if c.order >= 2 else "literal"
    if series and family == "list":
        spec.update(series=True, precheck=bool(c.order), steps_in_final_guard=1,
                    operations=c.order + c.scopes + c.call + 2)
    cpp = render(c, family, spec)
    shape = re.sub(r"\d+", "#", " ".join(cpp.split()))
    return dict(origin=kind, point=point, case=dict(c._asdict(), family=family),
                eligible=True, spec=spec, source_sha256=digest(cpp), structure_sha256=digest(shape),
                header_sha256=digest((ROOT / HEADERS[family]).read_text()))


def draws(boundaries):
    seed = int(os.environ.get("EPHYRA_SEED", 71026803))
    count = int(os.environ.get("EPHYRA_TESTS", 1))
    replay = os.environ.get("EPHYRA_REPLAY")
    if seed < 0 or count < 0 or (replay and not re.fullmatch(r"\d+:\d+", replay)):
        raise ValueError("expected nonnegative seed, count and seed:index point")
    points = [("draw", f"{seed}:{i}") for i in range(count)]
    settings = dict(SEED=seed, TESTS=count)
    if replay:
        settings["REPLAY"] = replay
        points.insert(0, ("replay", replay))
    batch = stream("draw", **settings) if points else []
    cases = [(k, point, c) for (k, point), c in zip(points, batch, strict=True)]
    if boundaries:
        cases.extend(("edge", f"edge-{i}", c) for i, c in enumerate(EDGES))
    if not cases:
        raise ValueError("empty or negative selection")
    return cases


def open_claim(family, answer, missing=False, series=False):
    model = "Chains" if family == "list" else "Owner"
    args = ""
    if not missing:
        if family == "list":
            args = " (push : Class.IntCall program V Chains.insert)"
        test = "Chains.vacant" if family == "list" else "Owner.target"
        args += f" (test : Class.Query program V {test})"
    extra = "import Theseus.Framework.Automatic.Series\n" if series else ""
    second = f"""
theorem folded {{V : Class.Realization Chains.shape}}
    (storage : WithInt program (Class.table V))
    (start : Class.DefaultCtor program V){args} :
    Complete program {answer} := by
  cpp_series storage start push test
""" if series else ""
    return f"""{extra}import Program
import Theseus.Applications.Mixed.ClassModels

namespace Campaign
open Theseus Theseus.Framework.Automatic Theseus.Applications.Mixed

set_option maxHeartbeats 25000000 in
theorem client {{V : Class.Realization {model}.shape}}
    (storage : WithInt program (Class.table V))
    (start : Class.DefaultCtor program V){args} :
    Complete program {answer} := by
  cpp_client
{second}
end Campaign
"""


def link_claim(family, answer, series=False):
    if family == "list":
        name, module, method = "IntList", "ChainAPI", "Nodes"
        model, laws, args = "Chains", "storage,start,call,test", "storage start call test"
    else:
        name, module, method = "Unique", "Owner", "Owner"
        model, laws, args = "Owner", "storage,start,test", "storage start test"
    alternate = f"""
theorem foldedVerified : Logic.VerifiedMain program (· = {answer}) (fun _ => False) := by
  have api := Applications.{method}.implementation linked
  obtain ⟨{laws}⟩ := Applications.Mixed.{model}.laws api
  exact (folded {args}).verified
""" if series else ""
    return f"""import Open
import Theseus.Applications.{module}
import Theseus.Applications.Mixed.ClassProviders

namespace Campaign
open Theseus Theseus.Framework.Automatic Theseus.Library.{name}

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem complete : Complete program {answer} := by
  have api := Applications.{method}.implementation linked
  obtain ⟨{laws}⟩ := Applications.Mixed.{model}.laws api
  exact client {args}

theorem verified : Logic.VerifiedMain program (· = {answer}) (fun _ => False) :=
  complete.verified
{alternate}
end Campaign
"""


def witness(family, answer):
    events = f"""theorem disposal : Projection program .all (initial program) [.boundary []]
    (.final (.normal {answer})) := by
  have fact := record_sound (mode := .all) done
  have clean : record program 2000 (initial program) = [.boundary []] := by decide +kernel
  rwa [clean] at fact""" if family == "unique" else f"""private def pair : List Event → Bool
  | [.acquire ⟨j,false,1⟩,.release b,.boundary []] => decide (b = ⟨j,false,1⟩)
  | _ => false

theorem disposal : ∃ j, Projection program .all (initial program)
    [.acquire ⟨j,false,1⟩,.release ⟨j,false,1⟩,.boundary []] (.final (.normal {answer})) := by
  have fact := record_sound (mode := .all) done
  have ok : pair (record program 2000 (initial program)) = true := by decide +kernel
  unfold pair at ok
  split at ok
  · rename_i j b eq
    obtain rfl := of_decide_eq_true ok
    exact ⟨j,eq ▸ fact⟩
  · contradiction"""
    return f"""import Program
import Theseus.Library.Execution
import Theseus.Library.Dynamic.EventWitness

namespace Campaign
open Theseus Theseus.Library Theseus.AllocationTrace
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem done : run program 2000 (initial program) = some (.normal {answer}) :=
  Execution.completed 2000 (by decide +kernel)

theorem witness : OutcomeOf program (.normal {answer}) := initial_sound done

{events}
end Campaign
"""


def audit(family, answer, gate, form, series):
    read_rule = {None:"Scalar.read", "outer":"WithInt.outer", "literal":"Expression.literalInt"}[form]
    model = "Nodes" if family == "list" else "Owner"
    view = "Chains" if family == "list" else "Owner"
    required = "``Framework.Automatic.Class.DefaultCtor.start,``Framework.Automatic.Class.Query.inspect"
    if family == "list":
        required += ",``Framework.Automatic.Class.IntCall.invoke"
    if gate:
        required += ",``Framework.Automatic.Expression.gate"
    storage = ("``Framework.Automatic.Scalar.cleanupTail,``Framework.Automatic.Expression.literalInt,"
               if series else
               f"``Framework.Automatic.Scalar.declare,``Framework.Automatic.{read_rule},"
               "``Framework.Automatic.Scalar.cleanupTail,``Framework.Automatic.Scalar.discharge,"
               "``Framework.Automatic.Table.Destructor.sum,")
    extra = """  audit "series" [``folded] (`Theseus.Applications.Owner :: `Theseus.Applications.Nodes :: ``client :: banned)
    [``program,``Framework.Automatic.Class.Cursor.verify,``Framework.Automatic.Class.Cursor.command,
     ``Framework.Automatic.Class.Cursor.choose,``Framework.Automatic.Class.Cursor.fold,
     ``Framework.Automatic.Class.Cursor.resume,``Framework.Automatic.Table.Destructor.cleanup]
  audit "series link" [``foldedVerified] (``client :: ``complete :: ``verified :: banned)
    [``folded,``linked,``Applications.Nodes.implementation,``Applications.Mixed.Chains.laws,
     ``Framework.Automatic.Complete.verified]
""" if series else ""
    fold_reports = "#print axioms folded\n#print axioms foldedVerified" if series else ""
    text = f"""import Link
import Witness
import Lean
open Lean Theseus Theseus.Logic
namespace Campaign

example : VerifiedMain program (· = {answer}) (fun _ => False) := verified
example : OutcomeOf program (.normal {answer}) := witness

theorem wrong : ¬ VerifiedMain program (· = {answer + 1}) (fun _ => False) := by
  intro bad
  exact (by decide : ({answer} : Int) ≠ {answer + 1}) (Outcome.normal.inj (bad.only witness))

set_option maxHeartbeats 12000000
run_cmd Lean.Elab.Command.liftCoreM do
  let names := (← getEnv).header.moduleNames.toList
  let bodies := names.filter fun m =>
    [`Theseus.Applications.Owner,`Theseus.Applications.ChainAPI,`Theseus.Applications.Nodes,
     `Theseus.Library.Unique.Library,`Theseus.Library.IntList.Library].any (·.isPrefixOf m)
  let old := [`Theseus.Library.Unique.Implementation,`Theseus.Library.IntList.Implementation,
    `Theseus.Library.Unique.Client,`Theseus.Library.IntList.Client,`Theseus.Applications.Mixed.Clients,
    `Theseus.Applications.Mixed.ClassClients,`Theseus.Applications.Mixed.ClassLink,
    `Theseus.Applications.Mixed.Link,`Theseus.Library.IntList.WithValue,`Theseus.Library.Unique.WithValue]
  importBarrier [`Open] (bodies ++ old ++ [`Link,`Witness,`Theseus.Library.Execution,
    `Theseus.Applications.Mixed.ClassProviders,`Theseus.Applications.Mixed.Register,
    `Theseus.Applications.Mixed.List,`Theseus.Applications.Mixed.Owner,`Theseus.Applications.Mixed.Methods])
  importBarrier [`Link] (`Witness :: old)
  importBarrier [`Witness] (bodies ++ old ++ [`Link,`Open,`Theseus.Applications.Mixed.Register])
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.traverse,`Theseus.OutcomeOf,
    `Theseus.Library.Unique.implementation,`Theseus.Library.IntList.implementation,
    `Theseus.Logic.adequacy,`Theseus.RollbackTrace.Walk,`Campaign.witness,`Campaign.disposal,
    `Theseus.Applications.Lists.scalar,`Theseus.Applications.Lists.read,
    `Theseus.Applications.Mixed.waiting,`Theseus.Applications.Mixed.token]
  audit "open" [``client] (`Theseus.Applications.Owner :: `Theseus.Applications.Nodes :: banned)
    [``program,{storage}``Framework.Automatic.Table.Introduction.liftWith,
     ``Framework.Automatic.Table.Operation.liftWith,``Framework.Automatic.Run.branch,{required}]
{extra}  audit "complete" [``complete] banned
    [``client,``linked,``Applications.{model}.implementation,``Applications.Mixed.{view}.laws,
     ``Framework.Automatic.Table.Inclusion.invoke,``Framework.Automatic.Table.Inclusion.drop]
  audit "result" [``verified] banned [``complete,``Framework.Automatic.Complete.verified]
  audit "witness" [``witness] [``VerifiedMain,``wp,``Segment,``client,``complete]
    [``program,``Library.Execution.completed,``OutcomeOf]
  audit "disposal" [``disposal] [``VerifiedMain,``wp,``Segment,``client,``complete]
    [``program,``AllocationTrace.Projection,``AllocationTrace.record_sound]
  audit "negative" [``wrong] [``complete,``verified] [``witness]

{fold_reports}
#print axioms client
#print axioms linked
#print axioms complete
#print axioms verified
#print axioms witness
#print axioms disposal
#print axioms wrong
end Campaign
"""
    screen(text)
    common = (ROOT / "tests/LogicDependencies.lean").read_text()
    walk = common[common.index("private def dependencies"):common.index("/-- A public tactic")]
    return text.replace("namespace Campaign", walk + "\nnamespace Campaign", 1)


def prepare(work, row, c, probes):
    family = row["case"]["family"]
    header = HEADERS[family]
    (work / header).parent.mkdir(parents=True)
    shutil.copyfile(ROOT / header, work / header)
    (work / "case.cpp").write_text(render(c, family, row["spec"]))
    link = ["--link", header]
    row["stage"] = "translation"
    program = translate(work, probes, [*link, "--declarations"])
    row.update(program_sha256=digest(program), stage="model and native comparison")
    execute(work, row["spec"]["allowed"], row, nodes=1000000, link=link)
    if probes:
        row["controls"].extend(["stale source", "edited translation", "stale header"])
    return program


def units(row, program):
    family = row["case"]["family"]
    answer, = row["spec"]["allowed"]
    series = row["spec"].get("series", False)
    return dict(Program=program, Open=open_claim(family, answer, series=series), Link=link_claim(family, answer, series),
                Witness=witness(family, answer), Audit=audit(family, answer, row["case"]["call"] != 0 and
                    not series, row["spec"].get("return_form"), series))


def count(row):
    return 9 if row["spec"].get("series") else 7


def negatives(row):
    family = row["case"]["family"]
    answer, = row["spec"]["allowed"]
    return {"Wrong": (open_claim(family, answer+1), f"⊢ {answer} = {answer+1}"),
            "Missing": (open_claim(family, answer, missing=True), "⊢ Expression")}


def prove(work, row, program, probes):
    row["proofs"] = {}
    for name, text in units(row, program).items():
        row["stage"] = name
        if name != "Audit":
            screen(text)
        start = monotonic()
        proc = lean(ROOT, work, name, text, SUPPORT)
        record = dict(status=proc.returncode, source_sha256=digest(text),
                      wall_s=monotonic()-start, log_sha256=digest(proc.stdout))
        row["proofs"][name] = record
        if proc.returncode:
            raise ValueError(f"{name}: {proc.stdout[:900]}")
        artifact = work / f"{name}.olean"
        record.update(bytes=artifact.stat().st_size, object_sha256=sha256(artifact.read_bytes()).hexdigest())
        if name == "Open":
            row["invocation"] = "cpp_client"
            row["automatic"] = True
        if name == "Audit":
            row["audited"] = check_axioms(text, proc.stdout, "Campaign")
            if row["audited"] != count(row):
                raise ValueError("incomplete audit")
            row["controls"].append("wrong answer refuted")
    if probes:
        for name, (text, residual) in negatives(row).items():
            row["stage"] = name
            proc = lean(ROOT, work, name, text, SUPPORT)
            if (proc.returncode != 1 or "case.cpp:" not in proc.stdout
                    or "unsolved goals" not in proc.stdout or residual not in proc.stdout
                    or (work / f"{name}.olean").exists()):
                raise ValueError(f"{name} should have left a source obligation: {proc.stdout[:650]}")
            row["controls"].append(name)
    row["stage"] = "replay"
    env = dict(os.environ, LEAN_PATH=str(work))
    lines = run(ROOT, row, "replay", "lake", "env", "leanchecker", "-v", *MODULES, env=env)
    if sorted(lines.splitlines()) != sorted(f"replaying {n}" for n in MODULES):
        raise ValueError(f"replay mismatch: {lines[:400]}")
    row["replayed"] = list(MODULES)


def trial(work, planned_case, c, probes):
    work.mkdir()
    start = monotonic()
    row = dict(planned_case, automatic=False, controls=[], stage="preflight")
    try:
        program = prepare(work, row, c, probes)
        prove(work, row, program, probes)
        if (digest((work / "case.cpp").read_text()) != row["source_sha256"]
                or digest((work / HEADERS[row["case"]["family"]]).read_text()) != row["header_sha256"]):
            raise ValueError("changed source during trial")
        row["stage"] = "complete"
    except Exception as exc:
        row["error"] = str(exc)
    finally:
        row["wall_s"] = monotonic()-start
        write(work / "result.json", row)
    return row


def generator_checks():
    stream("check")
    cases = stream("draw", SEED=71026803, TESTS=32)
    if len(cases) != 32 or {c.order for c in cases} != set(range(4)):
        raise ValueError("missing declaration orders")
    if {c.call for c in cases} != set(range(3)) or {c.scopes for c in cases} != set(range(4)):
        raise ValueError("missing branch or short-circuit variants")
    for i, case in enumerate(cases):
        for family in HEADERS:
            planned("draw", str(i), case, family)
            planned("draw", str(i), case, family, series=True)
    for i in (0, 1, 31):
        c = cases[i]
        if stream("draw", REPLAY=f"71026803:{i}", TESTS=0) != [c]:
            raise ValueError("changed replay")
        while smaller := next(c.smaller(), None):
            for family in HEADERS:
                prediction(smaller, family)
                for returns, series in ((False,False), (True,False), (False,True)):
                    a = planned("draw", "", c, family, returns, series)
                    b = planned("draw", "", smaller, family, returns, series)
                    if (a["structure_sha256"], a["spec"].get("return_form")) != (
                            b["structure_sha256"], b["spec"].get("return_form")):
                        raise ValueError("shrinker changed structure")
            c = smaller
        if c.style or c.n:
            raise ValueError("incomplete shrink")


def summarize(records, failures):
    return dict(planned=len(records), passed=len(records)-len(failures), failures=failures,
                  origins=dict(Counter(r["origin"] for r in records)),
                  first_closed=sum(r["automatic"] for r in records),
                  automatic=sum(r["automatic"] and r["stage"] == "complete" for r in records),
                  audited=sum(r.get("audited", 0) for r in records),
                  controls=sum(len(r["controls"]) for r in records),
                  native=sum(len(r.get("native", [])) for r in records),
                  shapes=len({r["structure_sha256"] for r in records}),
                  sources=len({r["source_sha256"] for r in records}))


def inputs(tasks):
    paths = ["fuzz/proof_campaign.py", "fuzz/source_views.py", "fuzz/examples/source_views.rs",
             "fuzz/comparison_validation.py", "tests/LogicDependencies.lean", "scripts/axiom_report.py"]
    return dict(planned=[t for t, _ in tasks], families=list(HEADERS),
                code_sha256=digest(Path(__file__).read_text()),
                drivers={p: digest((ROOT / p).read_text()) for p in paths})


def validate(work, tasks):
    """Check saved evidence against regenerated inputs. Never execute a saved command."""
    same(read(work / "inputs.json"), inputs(tasks), "mixed plans")
    versions(work)
    names = [f"{i:03}-{r['case']['family']}" for i, (r, _) in enumerate(tasks)]
    same(sorted(p.name for p in work.iterdir() if p.is_dir() and p.name[:1].isdigit()),
         sorted(names), "case directories")
    records = []
    with TemporaryDirectory() as temp, regenerate(Path(temp), {}, False):
        for i, (name, (expected, c)) in enumerate(zip(names, tasks, strict=True)):
            folder = work / name
            row = read(folder / "result.json")
            family = expected["case"]["family"]
            same({k: row[k] for k in expected}, expected, name)
            same([row["stage"], row["invocation"], row["automatic"]], ["complete", "cpp_client", True], name)
            require("error" not in row and not folder.is_symlink(), "incomplete mixed run")
            observations(row, expected["spec"]["allowed"], nodes=1000000)
            pattern = (r"allocation acquire ([1-9][0-9]*) single 1\nallocation release \1 single 1\n"
                       if family == "list" else "")
            require(re.fullmatch(pattern + r"allocation boundary 0\n", row["allocations"]),
                    "incorrect dynamic inventory")
            header = HEADERS[family]
            new = Path(temp) / name
            (new / header).parent.mkdir(parents=True)
            shutil.copyfile(ROOT / header, new / header)
            (new / "case.cpp").write_text(render(c, family, expected["spec"]))
            for key in (header, "case.cpp"):
                require((new / key).read_bytes() == (folder / key).read_bytes(), "source drift")
            program = translate(new, False, ["--link", header, "--declarations"])
            same(digest(program), row["program_sha256"], "translation digest")
            same(sorted(p.stem for p in folder.glob("*.olean")), sorted(MODULES), "positive modules")
            for unit, text in units(row, program).items():
                data = row["proofs"][unit]
                log = (folder / f"{unit}.log").read_text()
                successful_lean(folder, unit, text, dict(data, stdout=log, stderr=""))
                binary = (folder / f"{unit}.olean").read_bytes()
                same([data["object_sha256"], data["bytes"], data["log_sha256"], data["source_sha256"]],
                     [sha256(binary).hexdigest(), len(binary), digest(log), digest(text)], unit)
                if unit == "Audit":
                    same([check_axioms(text, log, "Campaign"), row["audited"]], [count(expected)] * 2, "proof inventory")
            controls = ["wrong answer refuted"]
            if i < len(HEADERS):
                controls = ["stale source", "edited translation", "stale header", *controls, *negatives(row)]
                for unit, (text, marker) in negatives(row).items():
                    log = (folder / f"{unit}.log").read_text()
                    require((folder / f"{unit}.lean").read_text() == text and
                            all(s in log for s in ("unsolved goals", "case.cpp:", marker)), unit)
            same(row["controls"], controls, "negative checks")
            replay = row["commands"]["replay"]
            same([replay["status"], row["replayed"]], [0, list(MODULES)], "replay")
            same(replay["cmd"], ["lake", "env", "leanchecker", "-v", *MODULES], "replay command")
            same(sorted((replay["stdout"] + replay["stderr"]).splitlines()),
                 sorted(f"replaying {n}" for n in MODULES), "replay inventory")
            records.append(row)
    totals = summarize(records, [])
    same(read(work / "summary.json"), totals, "mixed totals")
    return totals


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--boundaries", action="store_true", help="add both endpoint layouts")
    parser.add_argument("--series", action="store_true", help="also prove an arbitrary list-call fold")
    parser.add_argument("--returns", action="store_true", help="early read of an outer local or final literal")
    parser.add_argument("--check", action="store_true", help="only check generator and shrinker")
    parser.add_argument("--report", type=Path, help="validate saved results for the same selection")
    args = parser.parse_args()
    if args.series and args.returns:
        parser.error("choose one return grammar")
    if args.check and args.report:
        parser.error("choose one check mode")
    work = Path(mkdtemp(prefix="mixed-locals-")).resolve()
    if not args.report:
        print(work, flush=True)
    (work / "regressions").mkdir()
    os.environ.update(EPHYRA_REGRESSIONS_DIR=str(work / "regressions"), LEAN_NUM_THREADS="1",
                      CXX="g++", CLANGXX="clang++-22")
    checked("cargo", "build", "--manifest-path", "fuzz/Cargo.toml", "--locked",
            "--example", "proofs", "--example", "source_views")
    if args.check:
        generator_checks()
        print("mixed locals generator, branch variation, shrinker and replay passed")
        return
    batch = draws(args.boundaries)
    tasks = [(planned(k, point, c, f, args.returns, args.series), c) for k, point, c in batch for f in HEADERS]
    if args.report:
        print(json.dumps(validate(args.report.resolve(), tasks), sort_keys=True))
        return
    setup(work)
    write(work / "inputs.json", inputs(tasks))
    records, failures = [], []
    for i, (task, case) in enumerate(tasks):
        folder = f"{i:03}-{task['case']['family']}"
        row = trial(work / folder, task, case, i < len(HEADERS))
        records.append(row)
        if row["stage"] != "complete":
            failures.append(folder)
        print(folder, row["origin"], row["point"], row["stage"], row.get("error", ""), flush=True)
    totals = summarize(records, failures)
    write(work / "summary.json", totals)
    print(json.dumps(totals, sort_keys=True), flush=True)
    if failures or totals["passed"] != 2*len(batch) or totals["audited"] != sum(count(t) for t, _ in tasks):
        raise SystemExit("incomplete mixed locals campaign")


if __name__ == "__main__":
    main()
