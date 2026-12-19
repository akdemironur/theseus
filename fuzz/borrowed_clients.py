"""Source-only borrowed-object clients. The --fixture path never runs Ephyra."""
from argparse import ArgumentParser
from dataclasses import asdict
from pathlib import Path
import os
import shutil
from tempfile import mkdtemp
from time import monotonic

from proof_campaign import (BOUNDARIES, Case, HEADERS, ROOT, check_axioms, checked, draws,
                            execute, screen, translate)
from source_views import digest, lean, run as command, setup, write
from framework_measure import explicit_invocation


HEADER = HEADERS["queue"]
LINK = ("--link", HEADER)
FIXTURE = ROOT / "tests/framework/interleaved.cpp"


def client(answer):
    return f"""import Program
import Theseus.Applications.QueuePublic
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Queue

theorem caller {{V : View}} (spec : Spec program V) :
    VerifiedMain program (· = {answer}) (fun _ => False) := by
  cpp_client

end Campaign
"""


def controls(folder, record, src, answer):
    missing = "Framework.Borrowed.Contract program {Applications.Bounded.publicAPI V with values := []}"
    tests = [
        ("Wrong", client(answer + 1), ".correct"),
        ("Missing", src.replace("Spec program V", missing), "check for a unique method"),
        ("Duplicate", src.replace("(spec :", "(again : Spec program V) (spec :"),
         "ambiguous borrowed-object contracts"),
    ]
    for mod, bad, reason in tests:
        screen(bad)
        log = lean(folder, record, mod, bad, status=1)
        if reason not in log or log.count("error: unsolved goals") != 1 or log.count("error:") != 1:
            raise ValueError(f"{mod}: unexpected rejection")


def sources(answer, interleaved):
    linked = f"""import Use
import Theseus.Applications.QueueAPI
import Theseus.Logic.Normal
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Queue

theorem header : Header.Linked library program := by constructor <;> first | rfl | decide
theorem linked : VerifiedMain program (· = {answer}) (fun _ => False) :=
  caller (Applications.Bounded.implementation header)
theorem safe : NormalResult program {answer} := linked.normal
end Campaign
"""
    witness = f"""import Program
import Theseus.Library.Execution
namespace Campaign
open Theseus

set_option maxRecDepth 32768
theorem witness : OutcomeOf program (.normal {answer}) :=
  Library.Execution.witness 1400 (by decide +kernel)
end Campaign
"""
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- Coverage follows")]
    extra = ("[``Framework.Borrowed.Effect.output,``Framework.Borrowed.Effect.pass,"
             "``Framework.Borrowed.Effect.equal,``Framework.Borrowed.Apart.both,"
             "``Framework.Borrowed.Finish.data]" if interleaved else "[]")
    audit = """import Linked
import Witness
import Lean
import Theseus.Logic
open Lean Theseus Theseus.Logic
""" + traversal + f"""
run_cmd Lean.Elab.Command.liftCoreM do
  let mods := (← getEnv).header.moduleNames.toList
  let disallowed := mods.filter fun m =>
    [`Theseus.Library,`Theseus.Trial,`Theseus.Applications].any (·.isPrefixOf m) &&
      ![`Theseus.Library.Queue.Contract,`Theseus.Library.Queue.Public,`Theseus.Library.Queue.Automatic,
        `Theseus.Library.QueueAPI,`Theseus.Library.Queue.ClientArray,`Theseus.Library.Reverse.ClientArray,
        `Theseus.Library.Dynamic.Storage,`Theseus.Library.ScalarExit,`Theseus.Applications.QueuePublic].contains m
  importBarrier [`Use] (disallowed ++ [`Witness,`Linked,`Theseus.Logic.Witnesses])
  importBarrier [`Witness] [`Use,`Linked,`Theseus.Applications.QueueAPI]
  clientBoundary [`Use]
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.Steps,`Theseus.traverse,`Theseus.OutcomeOf,
    `Theseus.Reaches,`Theseus.Logic.Witnesses,`Theseus.Logic.adequacy,`Theseus.Library.Queue.Client]
  audit "Open borrowed client" [``Campaign.caller]
    ([``Applications.Bounded.implementation,``Library.Queue.library,``Library.Queue.concrete] ++ banned)
    ([``Framework.Borrowed.Plan.construct,``Framework.Borrowed.Plan.guard,``Framework.Borrowed.Return.prove,
      ``Framework.Borrowed.Sweep.data,``Indexed.retire_array,``Applications.Bounded.expose,
      ``Indexed.Method.unary,``Indexed.wp_call2] ++ {extra})
  audit "Resolved use" [``Campaign.linked] banned
    [``Applications.Bounded.implementation,``Campaign.header,``Campaign.caller]
  audit "Independent witness" [``Campaign.witness] [``Campaign.linked,``Campaign.caller,``VerifiedMain,``wp]
    [``initial_sound,``Theseus.run,``Campaign.program]

namespace Campaign
theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {answer} :=
  ⟨linked.only,fun h => h.symm ▸ witness⟩

theorem wrong : ¬ VerifiedMain program (· = {answer + 1}) (fun _ => False) := by
  intro bad
  have := Outcome.normal.inj (bad.only witness)
  omega

#print axioms caller
#print axioms header
#print axioms linked
#print axioms safe
#print axioms witness
#print axioms exactResult
#print axioms wrong
end Campaign
"""
    screen(audit.replace(traversal, ""))
    return linked, witness, audit


def evidence(folder, record, answer, interleaved):
    linked, witness, audit = sources(answer, interleaved)
    for mod, src in (("Linked", linked), ("Witness", witness)):
        screen(src)
        lean(folder, record, mod, src)
    report = lean(folder, record, "Audit", audit)
    if check_axioms(audit, report, "Campaign") != 7:
        raise ValueError("incomplete borrowed-client audit")


def check(folder, c, point):
    folder.mkdir()
    start = monotonic()
    record = dict(stage="prediction", point=point, case=asdict(c) if c else dict(family="queue"),
                  automatic_client=False, assisted_body=True)
    try:
        if c:
            spec, cpp = c.spec(), c.render("source")
        else:
            spec = dict(allowed=[71], capacities=[2, 1], initial=93, shared_output=[93, 42, 42, 71],
                        final=[[], []], retired=["second", "dest", "reply", "first", "source"])
            cpp = FIXTURE.read_text()
        answer, = spec["allowed"]
        code = client(answer)
        header = folder / HEADER
        header.parent.mkdir(parents=True)
        shutil.copy2(ROOT / HEADER, header)
        (folder / "case.cpp").write_text(cpp)
        record.update(spec=spec, header_sha256=digest(header.read_text()), source_sha256=digest(cpp),
                      client_sha256=digest(code))
        write(folder / "input.json", record)
        record["stage"] = "translation"
        record["program_sha256"] = digest(translate(folder, c is None, LINK))
        if c:
            record["stage"] = "observations"
            # Use the original proof campaign limit for Queue.
            execute(folder, spec["allowed"], record, nodes=10_000_000, link=LINK)
        else:
            result = command(folder, record, "search", os.environ["THESEUS"], "--all", "--coalesce",
                             "--fuel", "2000", "--nodes", "500000", *LINK, "case.cpp")
            if result != f"complete\nok {answer}\n":
                raise ValueError("two-object observation disagrees")
        lean(folder, record, "Program")
        if not explicit_invocation(code, "Campaign.caller", "client"):
            raise ValueError("expected one common application invocation")
        screen(code)
        lean(folder, record, "Use", code)
        if not c:
            controls(folder, record, code, answer)
        evidence(folder, record, answer, not c)
        record.update(stage="pass", automatic_client=True)
    except Exception as err:
        record["error"] = str(err)
    record["elapsed"] = monotonic() - start
    write(folder / "result.json", record)
    print(folder.name, point, record["stage"], record.get("error", "")[:500], flush=True)
    return record


def main():
    cli = ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--fixture", action="store_true")
    mode.add_argument("--boundaries", action="store_true")
    args = cli.parse_args()
    work = Path(mkdtemp(prefix="theseus-borrowed-")).resolve()
    print(work, flush=True)
    if args.fixture:
        os.environ["THESEUS"] = str(Path(os.getenv("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve())
        tasks = [(None, "interleaved")]
    else:
        setup(work)
        checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
        (work / "regressions").mkdir()
        os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
        tasks = [(c, point) for _, point, c in draws("queue")]
        if args.boundaries:
            tasks.extend((Case("queue", *params), f"edge-{i}")
                         for i, params in enumerate(BOUNDARIES["queue"]))
    if not tasks:
        cli.error("empty selection")
    summary = dict(planned=[(asdict(c) if c else None, point) for c, point in tasks],
                   code={str(path.relative_to(ROOT)): digest(path.read_text()) for path in
                         (Path(__file__).resolve(), ROOT / "fuzz/proof_queue.py",
                          ROOT / "fuzz/proof_campaign.py", ROOT / "scripts/framework_measure.py")})
    write(work / "summary.json", summary)
    records = [check(work / f"{i:03d}", c, point) for i, (c, point) in enumerate(tasks)]
    passed = sum(r["automatic_client"] for r in records)
    summary.update(passed=passed, failures=[r["point"] for r in records if not r["automatic_client"]],
                   sources=len({r["source_sha256"] for r in records if "source_sha256" in r}))
    write(work / "summary.json", summary)
    print(f"{passed}/{len(tasks)} automatic borrowed-object clients with witnesses")
    if len(tasks) != passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
