"""Serial Guard comparison against the byte-identical original client rows.

Execute from the project root. The opt-in replay checks the public Iris
caller and separately factors every full walk at the caller's re-entry.
"""
from argparse import ArgumentParser
from dataclasses import asdict
from hashlib import sha256
import os
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic

from comparison_cases import frozen, spec_hash
from comparison_validation import require
from proof_campaign import ROOT, execute, checked, draws, translate, screen, check_axioms
from source_views import setup, digest, write, run as run_command
from framework_measure import explicit_invocation
from automatic_guard import record_proof, open_claim
from proof_guard import controls, lean as legacy


SCRIPTS = ("RecoverContracts", "RecoverActivated", "RecoverLifecycle", "RecoverProvider")
CUT = ("CutScope", "CutMode", "CutThrough", "CutRoute", "CutApi", "CutImplementation")
HERE = Path(__file__).resolve().parent


def lean(folder, record, mod, text):
    path = folder / f"{mod}.lean"
    path.write_text(text)
    dest = path.with_suffix(".olean")
    out = run_command(folder, record, mod, "lake", "env", "lean", "-j1", "-M2200", "-R", folder,
                      "-o", dest, path, env=environment(folder))
    record["commands"][mod].update(olean_bytes=dest.stat().st_size,
                                   olean_sha256=sha256(dest.read_bytes()).hexdigest(),
                                   source_sha256=digest(text))
    return out


def environment(folder):
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (folder, folder.parent / "provider"))))


def replay(folder, record, modules):
    run_command(folder, record, "kernel", "lake", "env", "leanchecker", *modules, env=environment(folder))


def traversal(script):
    screen(script)
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    code = checks[checks.index("private def dependencies"):checks.index("/-- Coverage follows")]
    return script.replace("namespace Campaign", code + "\nnamespace Campaign", 1)


def shared():
    # Only data (including precise locations) and import routing change.
    # No client statement or result enters a parameterized body proof.
    for module in SCRIPTS:
        data = (ROOT / "Theseus/Applications" / f"{module}.lean").read_text()
        data = data.replace("Theseus.Library.Guard.Library", "ImplementationInput")
        data = data.replace("Library.Guard.library", "Campaign.library")
        for dependency in SCRIPTS:
            data = data.replace("Theseus.Applications." + dependency, dependency)
        screen(data)
        yield module, data
    for module in CUT:
        data = (HERE / f"{module}.lean").read_text()
        screen(data)
        yield module, data
    yield "BodyAudit", traversal("""import RecoverProvider
import CutApi
import CutImplementation
import Lean
open Lean Theseus Theseus.Logic

namespace Campaign
set_option maxHeartbeats 5000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let generic := [`CutThrough,`CutScope,`CutMode]
  let specific := [`RecoverContracts,`RecoverActivated,`RecoverLifecycle,`RecoverProvider,
    `CutRoute,`CutApi,`CutImplementation]
  let earlier := [`Theseus.Logic.Guard,`Theseus.Logic.GuardActions,`Theseus.Logic.GuardLifecycle,
    `Theseus.Logic.GuardLink,`Theseus.Logic.GuardIris,`Theseus.Logic.RestoreVerified,
    `Theseus.Logic.RestoreMain,`Theseus.Logic.RestoreClient,`Theseus.Logic.RestoreResults,
    `Theseus.Logic.Witnesses,`Theseus.Applications.RestoreAttempt,`Theseus.Applications.RestoreActivated,
    `Theseus.Applications.RecoverLifecycle,`Theseus.Applications.RecoverActivated,
    `Theseus.Applications.RecoverProvider,`Theseus.Library.Guard.Library]
  let outputs := [`Program,`Use,`Trace,`CutOpen,`Comparison,`Witness,`Link,`LegacyData]
  importBarrier generic (outputs ++ earlier ++ specific ++ [`ImplementationInput,
    `Theseus.Logic.GuardModel,`Theseus.Applications.RestoreDispatch])
  importBarrier specific (outputs ++ earlier)
  importBarrier [`RecoverProvider] (generic ++ [`CutImplementation,`CutApi,`CutRoute,
    `Theseus.Applications.RestoreDispatch])
  importBarrier [`CutImplementation] [`RecoverActivated,`RecoverProvider,`CutApi,`Theseus.Applications.RestoreDispatch]
  let ban := [`Theseus.run,`Theseus.explore,`Theseus.traverse,`Theseus.OutcomeOf,`Theseus.Logic.restore,
    `Theseus.Logic.Guard.attempt_verified,`Theseus.Logic.Guard.attempt_machine,`Theseus.Logic.Guard.attempt_link]
  let header := (← getEnv).header
  for mod in header.moduleNames, data in header.moduleData do
    if (generic ++ specific).contains mod then
      audit s!"provider and cut helpers {mod}" (data.constants.toList.map (·.name))
        (if generic.contains mod then `Theseus.Applications :: `Theseus.Library :: `Theseus.Logic.Guard :: ban
         else ban) []
  audit "Iris implementation" [``Applications.Restoration.Header.implementation] ban
    [``library,``Applications.Restoration.Header.operation,``Applications.Restoration.Header.guardDispose,
     ``Framework.Activation.Cleaning.explicit,``Framework.Write.spec,``Framework.Dispose.explicit]
  audit "semantic route" [``Applications.Restoration.Header.route] ban
    [``library,``Framework.Cut.Body.call,``Framework.Cut.Body.branch,``Framework.Cut.Body.raise,
     ``Framework.Cut.Body.ret,``Framework.Cut.Cleaning.explicit,``Framework.Dispose.explicit]
end Campaign
""")


def provider(folder, record, cpp):
    """Compile the imported common prefix once before the client proofs."""
    folder.mkdir()
    for link in (".lake", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        (folder / link).symlink_to(ROOT / link)
    (folder / "case.cpp").write_text(cpp)
    cmd = (os.environ["THESEUS"], "import", "case.cpp", "ImplementationInput.lean",
           "--name", "Campaign.library", "--library")
    run_command(folder, record, "write", *cmd, "--write")
    run_command(folder, record, "read", *cmd)
    imported = (folder / "ImplementationInput.lean").read_text()
    require(digest(cpp) in imported, "missing common prefix digest")
    screen(imported)
    modules = {"ImplementationInput": imported, **dict(shared())}
    for name, content in modules.items():
        lean(folder, record, name, content)
    replay(folder, record, modules)
    record["stage"] = "pass"


def legacy_data():
    """Load definitions alone for the downstream type comparison."""
    fixed = (ROOT / "fuzz/GuardCut.lean").read_text()
    contract = fixed[fixed.index("def GuardContract"):fixed.index("end Theseus.Logic")]
    cut = fixed[fixed.index("def GuardCut"):fixed.index("theorem guardCut")]
    context = legacy("RestoreMain")
    source = (context[context.index("def pos"):context.index("def referenceArg")] +
              context[context.index("def callInfo"):context.index("def call :=")] +
              context[context.index("def continuation"):context.index("def afterX")])
    data = f"""import Theseus.Logic.GuardSpec
namespace Theseus.Logic
open Guard RollbackTrace
{contract}
namespace RestoreClient
{source}
end RestoreClient
{cut}
end Theseus.Logic
"""
    require("theorem " not in data, "proof inserted in comparison data")
    return data


def direct(case):
    a, b = case.spec()["allowed"]
    yield "Use", f"""import Program
import Theseus.Applications.RestoreDispatch
namespace Campaign
open Theseus Theseus.Logic Theseus.Applications.Restoration
theorem caller (api : AttemptAt program) :
    VerifiedMain program (fun z => z = {a} ∨ z = {b}) (fun _ => False) := by
  cpp_client
end Campaign
"""
    yield "Trace", open_claim(a, b)
    yield "CutOpen", f"""import Program
import CutApi
namespace Campaign
open Theseus Theseus.Applications.Restoration Theseus.Framework.Cut
theorem cutOpen (api : Route program) :
    Through program (initial program) [Logic.Guard.event] (restored {case.n} (continuation program)) := by
  cpp_guard_cut api
end Campaign
"""
    yield "Link", f"""import Use
import Trace
import CutOpen
import RecoverProvider
import CutImplementation
namespace Campaign
open Theseus Theseus.Logic Theseus.Framework.Cut Theseus.Applications.Restoration

theorem implementation : AttemptAt program := Header.provide program rfl

theorem verified :
    VerifiedMain program (fun z => z = {a} ∨ z = {b}) (fun _ => False) :=
  caller implementation

theorem entries {{w : Word}} {{o : Outcome}}
    (walk : RollbackTrace.Walk program .all (initial program) w (.final o)) :
    w = [Guard.event] :=
  ((client implementation).observed walk).1

theorem resumeAtCaller :
    Through program (initial program) [Guard.event] (restored {case.n} (continuation program)) :=
  cutOpen (Header.routeAt program rfl)
end Campaign
"""
    yield "Witness", record_proof(a, b).replace("theorem caught ", "theorem witness ").replace(
        "theorem returned ", "theorem witness2 ")
    yield "LegacyData", legacy_data()
    yield "Comparison", f"""import Link
import Witness
import LegacyData
namespace Campaign
open Theseus Theseus.Logic Theseus.Applications.Restoration

def Domain (x : Int) : Prop := 1 ≤ x ∧ x ≤ 126 ∧ x ≠ 40
theorem admissible : Domain {case.n} := by unfold Domain; decide
theorem inhabited : ∃ x, Domain x := ⟨_,admissible⟩

example : GuardContract program → VerifiedMain program (fun z => z = {a} ∨ z = {b}) (fun _ => False) := caller
example : GuardContract program := implementation
example : continuation program = RestoreClient.continuation := rfl
example : VerifiedMain program (fun z => z = {a} ∨ z = {b}) (fun _ => False) := verified

theorem safe (s : State) (path : Reaches program .all (initial program) s) :
    match s with
    | .live .. => ∃ t, Step program .all s t
    | .final (.normal z) => z = {a} ∨ z = {b}
    | .final (.terminated _) | .final (.fault _) => False := by
  cases s with
  | live => exact adequacy verified _ path
  | final o => cases o <;> exact adequacy verified _ path

theorem observed {{w : Word}} {{o : Outcome}}
    (walk : RollbackTrace.Walk program .all (initial program) w (.final o)) :
    w = [Guard.event] ∧ GuardCut program {case.n} (initial program) o := by
  have exactWord := entries walk
  subst w
  exact ⟨rfl,resumeAtCaller o walk⟩

theorem exactSet (o : Outcome) :
    OutcomeOf program o ↔ o = .normal {a} ∨ o = .normal {b} := by
  constructor
  · intro reached
    have ok := verified.outcome reached
    cases o with
    | normal z => exact Or.imp (congrArg _) (congrArg _) ok
    | _ => exact False.elim ok
  · rintro (rfl|rfl)
    · exact witness
    · exact witness2

{controls(case.n)['omitted_outcome']}
end Campaign
"""

def checks():
    return traversal("""import Comparison
import Lean
open Lean Theseus Theseus.Logic

namespace Campaign
set_option maxHeartbeats 5000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let common := [`ImplementationInput,`RecoverProvider,`RecoverContracts,`RecoverActivated,
    `RecoverLifecycle,`CutImplementation,`CutScope,`CutMode,`Theseus.Applications.RestoreContracts]
  let historical := [`Theseus.Logic.RestoreMain,`Theseus.Logic.RestoreClient,`Theseus.Logic.RestoreResults,
    `Theseus.Logic.RestoreVerified,`Theseus.Logic.GuardActions,`Theseus.Logic.GuardLifecycle,
    `Theseus.Logic.GuardIris,`Theseus.Logic.Guard,`Theseus.Logic.Witnesses,`GuardFamily,
    `Theseus.Applications.RestoreActivated,`Theseus.Applications.RestoreAttempt,
    `Theseus.Applications.RestoreOpen,`Theseus.Applications.RecoverOpen,`Theseus.Applications.RecoverProvider,
    `Theseus.Applications.RestoreResults,`Theseus.Library.Guard.Recovered]
  let observations := [`Witness,`Theseus.Applications.BranchWitness]
  let openProofs := [`Use,`Trace,`CutOpen]
  importBarrier [`Use,`Trace] [`CutApi,`CutOpen,`CutRoute,`CutThrough]
  importBarrier [`CutOpen] [`Use,`Trace]
  importBarrier [`Use] [`Trace]
  importBarrier [`Trace] [`Use]
  importBarrier openProofs (common ++ historical ++ observations ++ [`LegacyData,`Link,`Comparison])
  clientBoundary openProofs
  importBarrier [`Link] (historical ++ observations ++ [`LegacyData,`Comparison])
  importBarrier [`Witness] (common ++ historical ++ openProofs ++
    [`Link,`LegacyData,`Theseus.Applications.RestoreDispatch,`CutApi])
  importBarrier [`LegacyData] (common ++ historical ++ openProofs ++ observations ++ [`Program,`Link])
  let ban := [`Theseus.run,`Theseus.traverse,`Theseus.explore,`Theseus.Logic.restore,`Theseus.OutcomeOf,
    `Theseus.Logic.Guard.attempt_verified,`Theseus.Logic.Guard.attempt_machine,`Theseus.Logic.Guard.attempt_link,
    `Theseus.Logic.adequacy]
  let only := `Theseus.Applications.Restoration.Header :: ban
  let iris := [``program,``Applications.Restoration.AttemptAt,``Applications.Restoration.applyAttempt,
    ``Arguments.call3,``Arguments.catchInt,``Arguments.endCaught,``Guard.event,``agreement,``HasInt.transport]
  let header := (← getEnv).header
  for mod in header.moduleNames, data in header.moduleData do
    if openProofs.contains mod then
      audit s!"open helper {mod}" (data.constants.toList.map (·.name)) only []
  for name in [``caller,``client] do
    audit "Iris client" [name] (``RollbackTrace.Walk :: only) iris
  audit "segment client" [``cutOpen] only
    [``program,``Arguments.call3,``Applications.Restoration.Route,``Framework.Cut.Through.arrive,
     ``Framework.Cut.splitAt]
  audit "Iris provider link" [``verified] ban [``caller,``implementation,
    ``Applications.Restoration.Header.implementation,``Applications.Restoration.Header.operation,
    ``Framework.Activation.Cleaning.explicit,``Framework.Dispose.explicit,``Framework.Write.spec]
  audit "caller re-entry" [``Campaign.observed] ban
    [``GuardCut,``entries,``client,``closed_post,``cutOpen,``Applications.Restoration.Header.route]
  audit "both witnesses" [``witness,``witness2] [``Segment,``wp,``VerifiedMain,``caller,``implementation]
    [``initial_sound,``Applications.Reach.viaFork_sound]
  audit "complete result" [``exactSet] [] [``witness,``witness2,``verified,``adequacy]

#print axioms caller
#print axioms client
#print axioms cutOpen
#print axioms implementation
#print axioms verified
#print axioms entries
#print axioms resumeAtCaller
#print axioms witness
#print axioms witness2
#print axioms admissible
#print axioms inhabited
#print axioms safe
#print axioms observed
#print axioms exactSet
#print axioms omitted_outcome
end Campaign
""")


def modules(case, program):
    out = {"Program": program, **dict(direct(case))}
    for name, content in out.items():
        screen(content)
    for mod, decl in (("Use", "caller"), ("Trace", "client")):
        require(explicit_invocation(out[mod], "Campaign." + decl, "client"), "expected one common invocation")
    out["Audit"] = checks()
    return out


def input_record(case, point):
    cpp = case.render("source")
    shape, spec = case.structure(), case.spec()
    return dict(point=point, case=asdict(case), spec=spec, shape=shape,
                source_sha256=digest(cpp), structure_sha256=digest(shape), spec_sha256=spec_hash(spec))


def fresh(folder, record, stage="fresh", status=0):
    cmd = (os.environ["THESEUS"], "import", "case.cpp", "Program.lean", "--name", "Campaign.program")
    out = run_command(folder, record, stage, *cmd, status=status)
    if status:
        require(out.startswith("Missing or stale translation "), "expected rejection of stale import")


def exercise(folder, case, point):
    folder.mkdir()
    start = monotonic()
    record = input_record(case, point)
    write(folder / "input.json", record)
    record.update(stage="import", automatic_client=False, assisted_body=True, assisted_cut=True)
    try:
        cpp = case.render("source")
        src = folder / "case.cpp"
        src.write_text(cpp)
        program = translate(folder, False)
        path = folder / "Program.lean"
        for stage, file, variant in (("stale", src, cpp + "// revised\n"),
                                     ("edited", path, program.replace('"d0"', '"d999"', 1))):
            before = file.read_text()
            try:
                file.write_text(variant)
                fresh(folder, record, stage, 1)
                require(file.read_text() == variant, "read-only check modified its input")
            finally:
                file.write_text(before)
        fresh(folder, record)
        record["stage"] = "execution"
        execute(folder, record["spec"]["allowed"], record)
        record["stage"] = "generation"
        proofs = modules(case, program)
        for mod, text in proofs.items():
            log = lean(folder, record, mod, text)
        require(check_axioms(proofs["Audit"], log, "Campaign") == 15, "missing reports")
        replay(folder, record, proofs)
        record.update(stage="pass", automatic_client=True,
                      controls=["omitted_outcome", "stale_source", "edited_id"])
    except Exception as err:
        record["error"] = str(err)
    record["elapsed"] = monotonic() - start
    write(folder / "result.json", record)
    print(folder.name, point, record["stage"], record.get("error", "")[:720], flush=True)
    return record

def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--direct", action="store_true", help="use the current Guard draw settings")
    mode.add_argument("--frozen", action="store_true", help="the 17 byte-identical Guard rows")
    parser.add_argument("--point", help="restrict --frozen to one SEED:INDEX or edge-INDEX")
    args = parser.parse_args()
    if args.point and not args.frozen:
        parser.error("--point requires --frozen")
    work = Path(mkdtemp(prefix="theseus-guard-comparison-")).resolve()
    print(work, flush=True)
    setup(work)
    checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
    (work / "regressions").mkdir()
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
    plans = frozen("guard", args.point) if args.frozen else [(c, point) for _, point, c in draws("guard")]
    if not plans:
        parser.error("empty selection")
    prefixes = {c.render("source").split("int main()")[0] for c, _ in plans}
    if len(prefixes) != 1:
        parser.error("expected one implementation")
    prefix, = prefixes
    summary = dict(selection=vars(args), planned=[(asdict(c), key) for c, key in plans],
                   common_sha256=digest(prefix), provider={},
                   settings={key: os.environ[key] for key in
                             ("EPHYRA_TESTS", "EPHYRA_SEED", "EPHYRA_REPLAY") if key in os.environ},
                   driver_sha256=digest(Path(__file__).read_text()), code=source_versions())
    write(work / "summary.json", summary)
    try:
        provider(work / "provider", summary["provider"], prefix)
    except Exception as err:
        summary.update(failures=[key for _, key in plans], error=str(err))
        raise
    finally:
        write(work / "summary.json", summary)
    records = [exercise(work / f"{i:03d}-guard", case, point)
               for i, (case, point) in enumerate(plans)]
    summary.update(passed=sum(r["automatic_client"] for r in records),
                   failures=[r["point"] for r in records if not r["automatic_client"]],
                   shapes=len({r["structure_sha256"] for r in records}),
                   sources=len({r["source_sha256"] for r in records}))
    write(work / "summary.json", summary)
    print(summary["passed"], "of", len(records), "automatic clients with assisted bodies and cuts")
    if summary["failures"]:
        raise SystemExit(1)


def source_versions():
    names = ("fuzz/automatic_guard.py", "fuzz/proof_guard.py", "fuzz/GuardCut.lean",
             "fuzz/comparison_cases.py", "fuzz/examples/proofs.rs", "verification/draws.tsv",
             "tests/fixtures/logic/restore.cpp")
    return {name: digest((ROOT / name).read_text()) for name in names}


def validate(directory):
    """Regenerate the selected inputs and validate the retained comparison evidence."""
    from guard_report import validate as validate_saved
    return validate_saved(directory)


if __name__ == "__main__":
    main()
