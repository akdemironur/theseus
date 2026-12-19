"""Verify FIFO clients from the launch comparison on both worker scripts."""
from argparse import ArgumentParser
from dataclasses import asdict
import os
from pathlib import Path
import shutil
from tempfile import mkdtemp
from time import monotonic

from comparison_cases import frozen, spec_hash
from proof_campaign import BINARY, ROOT, checked, draws, screen, translate
from proof_fifo import EXTERNAL, HEADER
from source_views import digest, setup, write, lean, run, check_axioms
from framework_measure import explicit_invocation

HERE = Path(__file__).resolve().parent
SOURCES = ("FifoContract", "FifoOpen", "FifoUse")


def link_and_witness(library):
    # Retain the original semantic statements, witness checker and budgets.
    # Split into independent modules before elaboration. The open client
    # is already closed and contains no operation list or scheduler choices.
    text = library.proof()
    pre, bodies = text.split("theorem header")
    rest, samples = bodies.split("def checked")
    sample, _ = samples.split("#print axioms caller")
    link = pre.replace("import FifoOpen", "import FifoUse").replace(
        "import Theseus.Library.Concurrent.ScheduleWorkers\n", "").replace(
        "import Theseus.Library.Queue.Implementation", "import Theseus.Applications.QueueAPI")
    link += "theorem header" + rest.replace("Queue.certified header", "Applications.Bounded.certified header")
    witness = """import FifoOpen
import Theseus.Library.Concurrent.ScheduleWorkers
namespace Campaign
open Theseus Theseus.Library Theseus.Library.Concurrent

def checked""" + sample
    return link+"end Campaign\n", witness+"end Campaign\n"


def audit(library):
    source = (ROOT / "tests/LogicDependencies.lean").read_text()
    checks = source[source.index("private def dependencies"):source.index("/-- A public tactic")]
    controls = library.controls()
    # Use the decoded output identifier in the alias refutation.
    controls["aliased_output"] = controls["aliased_output"].replace(
        'other := "d19"', "other := cfg.d.out").replace(
        "cfg,FIFO.config] at bound", "cfg,QueueWorkers.Input.cfg,FIFO.config] at bound")
    n = len(library.spec()["schedules"])
    witnesses = "".join(f"""
  audit "independent schedule {i}" [``Campaign.witness{str(i+1) if i else ''}]
    [``Campaign.verified,``Campaign.caller,``Campaign.implementation,``Verified,``VerifiedMain,``adequacy,``Triple,``Segment,``Theseus.explore,``Theseus.traverse]
    [``Scheduler.run,``Campaign.entry,``Campaign.program,``Path]
""" for i in range(n))
    return """import Link
import Witness
import Lean
open Lean Theseus Theseus.Logic Theseus.Library Theseus.Library.Concurrent
""" + checks + """
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let h := (← getEnv).header
  let old := [`Theseus.Library.Queue.Implementation,`Theseus.Library.Queue.Methods,
    `Theseus.Library.Concurrent.Program,`Theseus.Library.Concurrent.FifoLink,
    `Theseus.Library.Concurrent.FifoVerified,`Theseus.Library.Concurrent.FifoResults]
  importBarrier [`FifoOpen,`FifoUse,`FifoContract]
    (old ++ [`Witness,`Link,`Theseus.Library.Queue.Library,`Theseus.Library.Queue.Representation,
     `Theseus.Library.Concurrent.Scheduler,`Theseus.Library.Concurrent.ScheduleWorkers,
     `Theseus.Applications.QueueAPI])
  importBarrier [`Link] (old ++ [`Witness,`Theseus.Library.Concurrent.Scheduler])
  importBarrier [`Witness] (old ++ [`Link,`FifoUse,`Theseus.Applications.QueueAPI])
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.Steps,`Theseus.traverse,`Theseus.OutcomeOf,
    `Theseus.Reaches,`Theseus.Logic.adequacy,`Theseus.RollbackTrace.record,`Theseus.AllocationTrace.record,
    `Theseus.CoreLife.ground,`Theseus.CoreLife.Accepted,`Theseus.Fixture,`Theseus.Lifetime,
    `Theseus.Examples,`Theseus.Logic.restore,`Theseus.RollbackTrace.Walk,`Theseus.Library.Queue.certified,
    `Theseus.Library.Queue.implementation,`Theseus.Library.Concurrent.Scheduler]
  let hidden := [``Campaign.verified,``Campaign.implementation,``Applications.Bounded.certified,
    ``Queue.concrete,``Queue.library]
  for mod in h.moduleNames, data in h.moduleData do
    if [`FifoContract,`FifoOpen,`FifoUse].contains mod then
      audit s!"all helpers of {mod}" (data.constants.toList.map (·.name)) (hidden ++ banned) []
  audit "open FIFO client" [``Campaign.caller] (hidden ++ banned)
    [``Campaign.program,``Campaign.job,``QueueWorkers.parse,``FIFO.extract,``QueueWorkers.Checked.prove,
     ``QueueWorkers.Checked.entry,``FIFO.Entry,``FIFO.verify,``FIFO.method,``Queue.CertifiedSpec,
     ``Setup.pre,``Setup.cleanup,``FIFO.result]
  audit "certified FIFO operations" [``Campaign.implementation] (``Campaign.caller :: ``VerifiedMain :: banned)
    [``Campaign.program,``Campaign.header,``Header.Linked,``Applications.Bounded.certified,
     ``Applications.Bounded.push,``Applications.Bounded.pop,``Applications.Bounded.construct,``Applications.Bounded.destroy]
  audit "new provider" [``Campaign.verified] banned
    [``Campaign.header,``Campaign.implementation,``Applications.Bounded.certified,``Campaign.caller,``wp,``world]
  let noSearch := banned.filter (fun n => n != `Theseus.Reaches && n != `Theseus.RollbackTrace.Walk)
  audit "all finite paths" [``Campaign.safe] noSearch
    [``Campaign.verified,``Verified.adequacy,``Race.Trace.raceFree]
  audit "refinement" [``Campaign.linearized] noSearch
    [``Campaign.verified,``Verified.prefix,``FIFO.refinement,``FIFO.capacity,``FIFO.linearizes]
  audit "worker order" [``Campaign.finished] noSearch
    [``Campaign.verified,``Verified.joined,``FIFO.Entry.afterJoins,``FIFO.joined,``FIFO.scripts]
  audit "teardown" [``Campaign.cleaned] noSearch
    [``Campaign.verified,``FIFO.teardown,``Verified.recover,``Setup.cleanup]
  audit "observation" [``Campaign.observed] noSearch
    [``Campaign.verified,``Verified.outcome,``History.Schedule.conservation]
""" + witnesses + """
namespace Campaign
#print axioms entry
#print axioms admissible
#print axioms inhabited
#print axioms room
#print axioms caller
#print axioms header
#print axioms implementation
#print axioms verified
#print axioms safe
#print axioms linearized
#print axioms finished
#print axioms cleaned
#print axioms observed
end Campaign
""" + library.audit(controls)


def exercise(folder, case, point, negative):
    folder.mkdir()
    start = monotonic()
    library = case.library()
    cpp, spec = case.render("source"), case.spec()
    record = dict(point=point, case=asdict(case), spec=spec, source_sha256=digest(cpp),
                  spec_sha256=spec_hash(spec), structure_sha256=digest(case.structure()),
                  controls=[], stage="translation", automatic_client=False)
    write(folder / "input.json", record)
    try:
        (folder / "case.cpp").write_text(cpp)
        header = folder / HEADER
        header.parent.mkdir(parents=True)
        shutil.copy2(ROOT / HEADER, header)
        record["program"] = digest(translate(folder, negative, ("--link", HEADER, *EXTERNAL)))
        record["header"] = digest(header.read_text())
        if negative:
            record["controls"].extend(["stale_source", "stale_header", "edited_id"])
        record["stage"] = "execution"
        library.execute(folder, ROOT, BINARY, checked, record)
        lean(folder, record, "Program")
        for mod in SOURCES:
            code = (HERE / f"{mod}.lean").read_text()
            screen(code)
            if mod == "FifoUse" and not explicit_invocation(code, "Campaign.caller", "client"):
                raise ValueError("expected common invocation")
            out = lean(folder, record, mod, code)
            if mod == "FifoContract" and check_axioms(code, out, "QueueWorkers") != 3:
                raise ValueError("missing ABI proof audit")
        if negative:
            contract = "(spec : Queue.CertifiedSpec program V)"
            for name, replacement, reason in [
                    ("Missing", "", "missing certified queue contract"),
                    ("Ambiguous", "(other : Queue.CertifiedSpec program V) "+contract,
                     "ambiguous certified queue contracts")]:
                rejected = lean(folder, record, name, code.replace(contract, replacement), status=1)
                if reason not in rejected or "case.cpp" not in rejected or rejected.count("error:") != 1:
                    raise ValueError(f"{name} rejected at wrong stage: {rejected[:300]}")
                record["controls"].append(name)
        link, witness = link_and_witness(library)
        for mod, code in [("Link", link), ("Witness", witness)]:
            screen(code)
            lean(folder, record, mod, code)
        report = audit(library)
        output = lean(folder, record, "Audit", report)
        if check_axioms(report, output, "Campaign") != 15 + len(spec["schedules"]):
            raise ValueError("missing comparison audit")
        record["controls"].extend(library.controls())
        run(folder, record, "kernel", "lake", "env", "leanchecker", "Program", *SOURCES, "Link",
            "Witness", "Audit", env=dict(os.environ, LEAN_PATH=str(folder)))
        record.update(stage="pass", automatic_client=True)
    except Exception as exc:
        record["error"] = str(exc)
    record["elapsed"] = monotonic()-start
    write(folder / "result.json", record)
    print(point, record["stage"], record.get("error", "")[:950], flush=True)
    return record


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--frozen", action="store_true")
    mode.add_argument("--direct", action="store_true")
    parser.add_argument("--point", help="restrict --frozen to one SEED:INDEX or edge-INDEX")
    args = parser.parse_args()
    if args.point and not args.frozen:
        parser.error("--point requires --frozen")
    work = Path(mkdtemp(prefix="theseus-fifo-launch-")).resolve()
    print(work, flush=True)
    setup(work)
    checked("cargo", "build", "--manifest-path", "fuzz/Cargo.toml", "--locked", "--example", "proofs")
    (work / "regressions").mkdir()
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
    tasks = frozen("fifo", args.point) if args.frozen else [(c,p) for _,p,c in draws("fifo")]
    if not tasks:
        parser.error("empty selection")
    summary = dict(selection=vars(args), driver=digest(Path(__file__).read_text()),
                   modules={m: digest((HERE / f"{m}.lean").read_text()) for m in SOURCES},
                   planned=[(asdict(c),point) for c,point in tasks])
    write(work / "summary.json", summary)
    records = [exercise(work / f"{i:03}", c, p, i == 0 or p.endswith(":0"))
               for i, (c, p) in enumerate(tasks)]
    summary.update(passed=sum(r["automatic_client"] for r in records),
                   failures=[r["point"] for r in records if not r["automatic_client"]],
                   shapes=len({r["structure_sha256"] for r in records}),
                   sources=len({r["source_sha256"] for r in records}))
    write(work / "summary.json", summary)
    if summary["failures"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
