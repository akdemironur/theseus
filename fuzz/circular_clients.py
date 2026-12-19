"""Source-only ring clients. The --fixture path never runs Ephyra."""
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
from proof_ring import INCLUDE, SELECTION, pin

HEADER = HEADERS["ring"]
LINK = ("--link", HEADER, "--include", INCLUDE, "--instantiate", SELECTION)
FIXTURE = ROOT / "tests/framework/refill.cpp"


def traversals(c):
    capacity, first, lost = 1 + c.shape % 3, c.n % 3, 1 + c.k % 2
    rounds = 1 + c.shape // 4
    initial, weight = c.k - 1, 1 + c.n % 2
    last = first + capacity + lost - 1
    pushed = list(range(first, last + 1))
    # Prediction by slicing a mathematical list. Neither the source nor a Lean
    # intermediate state is read when constructing this oracle.
    view = pushed[-capacity:]
    prefix = pushed[:capacity]

    def dot(xs):
        return initial + sum((weight + i) * x for i, x in enumerate(xs * rounds))

    spec = dict(allowed=[dot(view)], capacity=capacity, inputs=pushed, traversals=rounds,
                registers=[weight, initial], post=view, rejecting_fifo=dot(prefix),
                retired=["value", *[f"cursor{i}" for i in range(rounds)], "total", "scale", "queue", "a"])
    if not 0 <= dot(prefix) < dot(view) <= 255:
        raise ValueError("invalid generated domain")
    lines = [
        "#include <nonstd/ring_span.hpp>", "", "int main() {",
        f"  int a[{capacity}] = {{}};",
        f"  nonstd::ring_span<int> queue(a, a + {capacity});",
        f"  for (int value = {first}; value <= {last}; ++value) queue.push_back(value);",
        f"  int scale = {weight};", f"  int total = {initial};",
    ]
    for i in range(rounds):
        it = f"cursor{i}"
        lines += [f"  for (auto {it} = queue.begin(); {it} != queue.end(); ++{it}) {{",
                  f"    total += scale * *{it};", "    ++scale;", "  }"]
    return spec, "\n".join([*lines, "  return total;", "}", ""])


def client(answer):

    return f"""import Program
import Theseus.Applications.CircularMode
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Ring

theorem caller {{V : View}} {{A : Attachment}} {{I : IteratorView}} {{L : IteratorLifetime I}}
    (spec : API program V A I L) (restore : Recover V A) :
    VerifiedMain program (· = {answer}) (fun _ => False) := by
  cpp_client

end Campaign
"""


def controls(folder, record, src, answer):
    tests = [
        ("WrongPolicy", client(answer - 1), "check selected method"),
        ("Missing", src.replace("(restore : Recover V A)", ""), "⊢ Recover V A"),
        ("Duplicate", src.replace("(spec :", "(again : API program V A I L) (spec :"),
         "ambiguous contracts"),
    ]
    for mod, bad, reason in tests:
        screen(bad)
        log = lean(folder, record, mod, bad, status=1)
        if reason not in log or log.count("error: unsolved goals") != 1 or log.count("error:") != 1:
            raise ValueError(f"{mod}: unexpected rejection")


def sources(answer, fifo, refill, loops):
    linked = f"""import Use
import Theseus.Library.Ring.Recovery
import Theseus.Library.Ring.EndRule
import Theseus.Library.Ring.Library
import Theseus.Logic.Normal
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Ring

theorem header : Header.Linked library program := by constructor <;> first | rfl | decide
theorem linked : VerifiedMain program (· = {answer}) (fun _ => False) :=
  caller (api header) recover
theorem safe : NormalResult program {answer} := linked.normal
end Campaign
"""
    witness = f"""import Program
import Theseus.Library.Execution
namespace Campaign
open Theseus

set_option maxRecDepth 65536
theorem witness : OutcomeOf program (.normal {answer}) :=
  Library.Execution.witness 5000 (by decide +kernel)
end Campaign
"""
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- Coverage follows")]
    if loops:
        extra = ("[``Applications.Circular.Loops.rangeLoop,``Applications.Circular.Loops.visit,"
                 "``Applications.Circular.Loops.product,``Applications.Circular.Loops.registerReturn,"
                 "``Library.Ring.Client.append,``Library.Ring.Client.readAt,"
                 "``Library.Ring.Client.moveNext,``Library.Ring.Client.compareEnd]")
    else:
        extra = ("[``Framework.Dialogue.Run.statement,``Applications.Circular.readReturn,"
                 "``Applications.Circular.materialize,``Applications.Circular.takeFirst]")
        if refill:
            extra += (" ++ [``Framework.Dialogue.Run.branch,``Framework.Dialogue.Read.unequal,"
                      "``Applications.Circular.inspectEnd,``Library.Ring.Client.loadLoan]")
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
      ![`Theseus.Library.Reverse.ClientArray,`Theseus.Library.Queue.ClientArray,
        `Theseus.Library.Dynamic.Storage,`Theseus.Library.ScalarExit,
        `Theseus.Library.Ring.Public,`Theseus.Library.Ring.Contract,
        `Theseus.Library.Ring.Automatic,`Theseus.Library.Ring.Lifetime,
        `Theseus.Library.Ring.Provision,`Theseus.Library.Ring.RecoveryContract,`Theseus.Library.Ring.IteratorContract,
        `Theseus.Library.Ring.Ends,`Theseus.Library.Ring.IteratorResult,
        `Theseus.Library.Ring.IteratorLifetime,`Theseus.Library.Ring.Dispatch,
        `Theseus.Library.Ring.IteratorCreation,`Theseus.Library.Ring.API,
        `Theseus.Applications.CircularBase,`Theseus.Applications.CircularFrame,
        `Theseus.Applications.CircularExit,`Theseus.Applications.CircularFocus,
        `Theseus.Applications.CircularStart,`Theseus.Applications.CircularRead,
        `Theseus.Library.ScalarTemporary,`Theseus.Applications.CircularTemporary,
        `Theseus.Library.ReservedInt,`Theseus.Applications.CircularSave,
        `Theseus.Applications.CircularReturn,`Theseus.Applications.CircularCounter,
        `Theseus.Applications.CircularIndex,`Theseus.Applications.CircularInsert,
        `Theseus.Applications.CircularFill,`Theseus.Library.Ring.IteratorSyntax,
        `Theseus.Library.Method,`Theseus.Library.Padding,
        `Theseus.Library.Ring.IteratorLeave,`Theseus.Library.Ring.IteratorDispatch,
        `Theseus.Library.Ring.IteratorDereference,`Theseus.Applications.CircularProduct,
        `Theseus.Applications.CircularAccumulate,`Theseus.Applications.CircularTraverse,
        `Theseus.Applications.CircularClose,`Theseus.Applications.CircularFold,
        `Theseus.Applications.CircularRegisters,`Theseus.Applications.CircularLoops,
        `Theseus.Applications.CircularMode].contains m
  importBarrier [`Use] (disallowed ++ [`Witness,`Linked,`Theseus.Logic.Witnesses])
  importBarrier [`Witness] [`Use,`Linked,`Theseus.Library.Ring.EndRule]
  clientBoundary [`Use]
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.Steps,`Theseus.traverse,`Theseus.OutcomeOf,
    `Theseus.Reaches,`Theseus.Logic.Witnesses,`Theseus.Logic.adequacy,
    `Theseus.Library.Ring.Client.verifyWindow,`Theseus.Library.Ring.Client.verifyWeighted,
    `Theseus.Library.Ring.Client.verifyHistory]
  audit "Open circular client" [``Campaign.caller]
    ([``Library.Ring.api,``Library.Ring.library,``Library.Ring.concrete] ++ banned)
    ([``Applications.Circular.start,``Applications.Circular.destroy,
      ``Applications.Circular.sweep,``Indexed.retire_array] ++ {extra})
  audit "Resolved use" [``Campaign.linked] banned
    [``Library.Ring.api,``Library.Ring.recover,``Campaign.header,``Campaign.caller]
  audit "Independent witness" [``Campaign.witness] [``Campaign.linked,``Campaign.caller,``VerifiedMain,``wp]
    [``initial_sound,``Theseus.run,``Campaign.program]

namespace Campaign
theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {answer} :=
  ⟨linked.only,fun h => h.symm ▸ witness⟩

theorem wrong : ¬ VerifiedMain program (· = {fifo}) (fun _ => False) := by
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


def evidence(folder, record, answer, fifo, refill, loops):
    linked, witness, audit = sources(answer, fifo, refill, loops)
    for mod, src in (("Linked", linked), ("Witness", witness)):
        screen(src)
        lean(folder, record, mod, src)
    report = lean(folder, record, "Audit", audit)
    if check_axioms(audit, report, "Campaign") != 7:
        raise ValueError("incomplete circular-client audit")


def check(folder, c, point, loops):
    folder.mkdir()
    start = monotonic()
    record = dict(stage="prediction", point=point, case=asdict(c) if c else dict(family="ring"),
                  automatic_client=False, loops=loops, assisted_body=False)
    try:
        if loops:
            spec, cpp = traversals(c)
        elif c:
            spec, cpp = c.spec(), c.render("source")
        else:
            spec = dict(allowed=[14], capacity=2, inputs=[11, 12, 13, 14],
                        windows=[[11], [11, 12], [12], [12, 13], [13, 14]],
                        post=[13, 14], rejecting_fifo=13)
            cpp = FIXTURE.read_text()
        answer, = spec["allowed"]
        code = client(answer)
        pin(ROOT)
        selection = folder / SELECTION
        selection.parent.mkdir(parents=True)
        shutil.copy2(ROOT / SELECTION, selection)
        record["selection_sha256"] = digest(selection.read_text())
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
            execute(folder, spec["allowed"], record, nodes=500_000, link=LINK)
        else:
            result = command(folder, record, "search", os.environ["THESEUS"], "--all", "--coalesce",
                             "--fuel", "5000", "--nodes", "500000", *LINK, "case.cpp")
            if result != f"complete\nok {answer}\n":
                raise ValueError("refill observation disagrees")
        lean(folder, record, "Program")
        if not explicit_invocation(code, "Campaign.caller", "client"):
            raise ValueError("expected one common application invocation")
        screen(code)
        lean(folder, record, "Use", code)
        if not c:
            controls(folder, record, code, answer)
        evidence(folder, record, answer, spec["rejecting_fifo"], not c, loops)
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
    cli.add_argument("--traversal", action="store_true", help="generate counted fills and iterator folds")
    args = cli.parse_args()
    if args.traversal and args.fixture:
        cli.error("choose traversal or fixture")
    work = Path(mkdtemp(prefix="theseus-circular-")).resolve()
    print(work, flush=True)
    if args.fixture:
        os.environ["THESEUS"] = str(Path(os.getenv("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve())
        tasks = [(None, "refill")]
    else:
        setup(work)
        checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
        (work / "regressions").mkdir()
        os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
        tasks = [(c, point) for _, point, c in draws("ring")]
        if args.boundaries:
            tasks.extend((Case("ring", *params), f"edge-{i}")
                         for i, params in enumerate(BOUNDARIES["ring"]))
    if not tasks:
        cli.error("empty selection")
    summary = dict(planned=[(asdict(c) if c else None, point) for c, point in tasks],
                   code={str(path.relative_to(ROOT)): digest(path.read_text()) for path in
                         (Path(__file__).resolve(), ROOT / "fuzz/proof_ring.py",
                          ROOT / "fuzz/proof_campaign.py", ROOT / "scripts/framework_measure.py")})
    write(work / "summary.json", summary)
    records = [check(work / f"{i:03d}", c, point, args.traversal) for i, (c, point) in enumerate(tasks)]
    passed = sum(r["automatic_client"] for r in records)
    summary.update(passed=passed, failures=[r["point"] for r in records if not r["automatic_client"]],
                   sources=len({r["source_sha256"] for r in records if "source_sha256" in r}))
    write(work / "summary.json", summary)
    print(f"{passed}/{len(tasks)} automatic ring clients with witnesses")
    if len(tasks) != passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
