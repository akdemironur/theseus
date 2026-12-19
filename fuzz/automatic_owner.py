"""Opt-in replay of the Unique and IntList grammars with strict cpp_client and optional composition.

For each Ephyra draw the public source and expected result determine the open
claim. The same caller can include a pure second library in the result. It adds
five to the observed payload in either operand order, preserving ownership
and disposal inventory. The largest returns are 240 + 7 + 5 for payment and
230 + 3 * 8 for lists, within one byte.
Pending owners remain alive until the value has been read or thrown.
"""
from argparse import ArgumentParser
from dataclasses import asdict
from hashlib import sha256
import os
from pathlib import Path
import shutil
from tempfile import mkdtemp
from time import monotonic

from proof_campaign import (BOUNDARIES, Case, ROOT, check_axioms, checked, draws,
                            execute, lean, screen, translate, write)
from proof_unique import HEADER, Unique
from proof_list import HEADER as LIST_HEADER, IntList

SUPPORT = ROOT / ".lake/build/lib/lean"
LIB = Path(__file__).resolve().parents[1] / "examples/library"
IMPLEMENTATIONS = {"base": "single", "combined": "summed"}


class GatedMove(Unique):
    """A live owner reaches an early literal return after transfer."""
    @property
    def caught(self):
        return False

    def spec(self):
        # A successful move leaves only the destination non-null.
        answer = self.initial // 2 + self.delta + 1
        return dict(super().spec(), allowed=[answer], destination=True, source=False)

    def source(self):
        moved = "origin.get() != nullptr"
        owned = "target.get() != nullptr"
        first = f"{moved} && {owned}"
        second = f"{moved} || {owned}"
        if self.shape & 1:
            first = f"!({owned} || {moved})"
        if self.shape >= 2:
            second = f"{owned} && !({moved})"
        if self.shape >= 4:
            second = f"({moved} || {owned}) && {owned}"
        return f"""#include "{HEADER}"
int main() {{
  UniqueInt origin(new int({self.values[0]}));
  UniqueInt target(static_cast<UniqueInt&&>(origin));
  if ({first}) return 0;
  if ({second}) return {self.initial // 2 + self.delta + 1};
  return 255;
}}
"""


class GatedPop(IntList):
    """Popping the right list would change the disposal order."""
    def source(self):
        src = super().source()
        last = "if (a.try_pop_front(out)) return out;"
        # The left chain is nonempty here. Its first pop succeeds.
        choice = "(!a.empty() && a.try_pop_front(out)) || b.try_pop_front(out)"
        if self.twice:
            choice = "a.try_pop_front(out) || (b.try_pop_front(out) && !a.empty())"
        assert src.count(last) == 1
        return src.replace(last, f"""if (a.empty() && b.try_pop_front(out)) return 1;
  if ({choice}) return out;""")


class Payment(Unique):
    def spec(self):
        original = super().spec()
        balance, = original["allowed"]
        return dict(original, credit=5, allowed=[balance + 5])

    def source(self):
        original = super().source()
        if original.count(".get();") != 1:
            raise ValueError("expected one terminal read")
        source = original.replace(HEADER, "examples/library/joined.hpp")
        return source.replace(".get();", ".get() + bonus();")


def open_claim(answer, mixed, lists):
    api, model = ('ChainCallerRegister', 'IntList') if lists else ('OwnerRegistration', 'Unique')
    interface = "import Theseus.Framework.Automatic.Observation\n" if mixed else ""
    target = 'def award := cpp_select% (select program_declarations (.free "bonus"))\n' if mixed else ""
    credit = " (credit : Observation program award.key 5)" if mixed else ""
    return f"""import Program
import Theseus.Applications.{api}
{interface}
namespace Campaign
open Theseus Theseus.Library.{model} Theseus.Framework Theseus.Framework.Automatic
{target}
theorem client {{V : View}} (owners : Spec program V){credit} :
    Complete program {answer} := by
  cpp_client
end Campaign
"""


def linkage(answer, implementation, lists):
    api, model, provider = ('ChainAPI', 'IntList', 'Nodes') if lists else ('Owner', 'Unique', 'Owner')
    body = "import Theseus.Applications.Credit\n" if implementation else ""
    credit = f" (Applications.Credit.{implementation} award rfl)" if implementation else ""
    return f"""import Open
import Theseus.Applications.{api}
{body}
namespace Campaign
open Theseus Theseus.Library.{model}
theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : Logic.VerifiedMain program (· = {answer}) (fun _ => False) :=
  (client (Applications.{provider}.implementation header){credit}).verified
end Campaign
"""


def record_proof(library, answer):
    if isinstance(library, IntList):
        return f"""import Program
import Theseus.Library.Execution
import Theseus.Library.Dynamic.EventWitness
namespace Campaign
open Theseus Theseus.Library Theseus.AllocationTrace
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem fixed : run program 2000 (initial program) = some (.normal {answer}) :=
  Execution.completed 2000 (by decide +kernel)
theorem witness : OutcomeOf program (.normal {answer}) := initial_sound fixed

{library.inventory_proof()}
end Campaign
"""
    inventory = "order_witness" if library.caught else "moved_witness"
    return f"""import Program
import Theseus.Library.Execution
import Theseus.Library.Unique.EventWitness
namespace Campaign
open Theseus Theseus.Library Theseus.Library.Unique
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
private theorem done : run program 1200 (initial program) = some (.normal {answer}) :=
  Execution.completed 1200 (by decide +kernel)
theorem witness : OutcomeOf program (.normal {answer}) := initial_sound done
theorem disposal : {library.projection()} :=
  Events.{inventory} done (by decide +kernel)
end Campaign
"""


def audit(library, answer, implementation, extra_rules=()):
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    op = ", ``Framework.Automatic.Observation.silent, ``Framework.Automatic.computeAdd" if implementation else ""
    body = f", ``Applications.Credit.{implementation}" if implementation else ""
    if isinstance(library, IntList):
        required = """``Library.IntList.Spec,``Applications.Lists.pop,``Applications.Lists.discharge,
     ``Framework.Automatic.Table.transact,``Framework.Automatic.Run.inner"""
        provider = "Nodes"
    else:
        required = f"""``Library.Unique.Spec,``Applications.Owning.read,``Applications.Owning.cleanup,
     ``Framework.Automatic.Frame.update{op}"""
        provider = "Owner"
    if isinstance(library, (GatedMove, GatedPop)):
        if isinstance(library, GatedMove):
            required = """``Library.Unique.Spec,``Applications.Owning.get,``Applications.Owning.cleanup,
     ``Framework.Automatic.Run.inner,``Framework.Automatic.Local.literalInt"""
        required += ", ``Framework.Automatic.Expression.gate, ``Framework.Automatic.Run.branch"
    required += "".join(f", ``Framework.Automatic.{rule}" for rule in extra_rules)
    report = f"""import Link
import Witness
import Lean
open Lean Theseus Theseus.Logic
namespace Campaign
example : VerifiedMain program (· = {answer}) (fun _ => False) := verified
example : OutcomeOf program (.normal {answer}) := witness
example : {library.projection()} := disposal

set_option maxHeartbeats 10000000
run_cmd Lean.Elab.Command.liftCoreM do
  let header := (← getEnv).header
  let old := [`Theseus.Library.Unique.Client,`Theseus.Library.Unique.Methods,
    `Theseus.Library.Unique.Implementation,`Theseus.Library.Unique.Link,`Theseus.Library.Unique.Results,
    `Theseus.Library.IntList.Client,`Theseus.Library.IntList.ClientSyntax,`Theseus.Library.IntList.ClientScript,
    `Theseus.Library.IntList.Implementation,`Theseus.Library.IntList.Methods,`Theseus.Library.IntList.Trace,
    `Theseus.Library.IntList.Link,`Theseus.Library.IntList.Results,`Theseus.Applications.ChainLink]
  let privateModules := header.moduleNames.toList.filter fun m =>
    m.toString.startsWith "Theseus.Applications.Owner" && ![
      `Theseus.Applications.OwnerRegistration,`Theseus.Applications.OwnerLedger,
      `Theseus.Applications.OwnerMethod,`Theseus.Applications.OwnerObserve,
      `Theseus.Applications.OwnerUpdate,`Theseus.Applications.OwnerDeclare,
      `Theseus.Applications.OwnerTransfer].contains m
  importBarrier [`Open] (privateModules ++ old ++ [`Witness,`Link,`Theseus.Applications.Credit,
    `Theseus.Library.Unique.Library,`Theseus.Library.Unique.Layout,`Theseus.Library.Unique.Record,
    `Theseus.Applications.ChainAPI,`Theseus.Library.IntList.Library,`Theseus.Library.IntList.View,
    `Theseus.Library.IntList.Representation,`Theseus.Library.IntList.Program])
  importBarrier [`Link] (`Witness :: old)
  importBarrier [`Witness] [`Open,`Link,`Theseus.Applications.Owner,`Theseus.Applications.OwnerRegistration,
    `Theseus.Applications.ChainAPI,`Theseus.Applications.ChainCallerRegister]
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.traverse,`Theseus.OutcomeOf,
    `Theseus.Library.Unique.implementation,`Theseus.Library.Unique.Caller,`Theseus.Library.Unique.Client,
    `Theseus.Logic.adequacy,`Theseus.RollbackTrace.Walk,`Theseus.Library.IntList.implementation,
    `Theseus.Library.IntList.Caller,`Theseus.Library.IntList.Client]
  audit "open" [``client] (`Theseus.Applications.Owner :: `Theseus.Applications.Nodes :: `Theseus.Applications.Credit :: banned)
    [``program,{required}]
  audit "link" [``verified] banned
    [``client,``header,``Applications.{provider}.implementation,``Framework.Automatic.Complete.verified{body}]
  audit "inventory" [``disposal,``witness] [``wp,``VerifiedMain,``Segment]
    [``Library.Execution.completed,``AllocationTrace.Projection,``OutcomeOf]
#print axioms client
#print axioms verified
#print axioms witness
#print axioms disposal
end Campaign
"""
    # The existing audit traversal itself prints "unexpected axiom" on failure.
    screen(report)
    return report.replace("namespace Campaign", traversal + "\nnamespace Campaign", 1)


def exercise(work, kind, point, case, variant, *, unmerged=False):
    work.mkdir()
    implementation = IMPLEMENTATIONS.get(variant)
    library = Payment(case.shape, case.n, case.k) if implementation else case.library()
    if variant == "gated":
        generator = GatedPop if case.family == "list" else GatedMove
        library = generator(case.shape, case.n, case.k)
    spec = library.spec()
    answer, = spec["allowed"]
    cpp = library.source()
    storage = work / "examples/library"
    storage.mkdir(parents=True)
    lists = case.family == 'list'
    header = LIST_HEADER if lists else HEADER
    shutil.copy2(ROOT / header, work / header)
    nested = []
    if implementation:
        (storage / variant).mkdir()
        bonus = storage / variant / "bonus.hpp"
        shutil.copy2(LIB / variant / "bonus.hpp", bonus)
        header = "examples/library/joined.hpp"
        (work / header).write_text(f'#include "unique_int.hpp"\n#include "{variant}/bonus.hpp"\n')
        nested = [work / HEADER, bonus]
    link = ["--link", header]
    metadata = dict(kind=kind, point=point, case=asdict(case), variant=variant, spec=spec,
                    source=sha256(cpp.encode()).hexdigest(), times={}, stage="import")
    (work / "case.cpp").write_text(cpp)
    try:
        program = translate(work, False, [*link, "--declarations"], nested)
        metadata["program"] = sha256(program.encode()).hexdigest()
        metadata["stage"] = "execution"
        # A second reversal after reuse needs the list campaign's full node budget.
        nodes = 100_000_000 if lists else 10_000_000
        # GatedPop with reuse and two reversals exhausts the original DFS
        # budget. Pick the traversal before execution and retain its identity.
        execute(work, spec["allowed"], metadata, nodes=nodes, link=link,
                merge_equal=isinstance(library, GatedPop) and not unmerged)
        for name, content in (("Program", program), ("Open", open_claim(answer, implementation, lists)),
                              ("Link", linkage(answer, implementation, lists)),
                              ("Witness", record_proof(library, answer)),
                              ("Checks", audit(library, answer, implementation))):
            metadata["stage"] = name
            if name != "Checks":
                screen(content)
            start = monotonic()
            result = lean(ROOT, work, name, content, SUPPORT)
            metadata["times"][name] = monotonic() - start
            if result.returncode:
                raise ValueError(f"{name}.log\n{result.stdout[:1200]}")
        if check_axioms(content, result.stdout, "Campaign") != 4:
            raise ValueError("incomplete reports")
        if variant == "gated":
            wrong = (answer + 1) % 256
            refute = f"""import Witness
import Theseus.Logic.WP
namespace Campaign
open Theseus Theseus.Logic
theorem rejected : ¬ VerifiedMain program (· = {wrong}) (fun _ => False) := by
  intro bad
  have eq := Outcome.normal.inj (bad.only witness)
  exact (by decide : ({answer} : Int) ≠ {wrong}) eq
#print axioms rejected
end Campaign
"""
            metadata["stage"] = "refutation"
            screen(refute)
            proof = lean(ROOT, work, "Refute", refute, SUPPORT)
            if proof.returncode or check_axioms(refute, proof.stdout, "Campaign") != 1:
                raise ValueError(proof.stdout[:500])
            metadata["stage"] = "wrong caller"
            bad = lean(ROOT, work, "Wrong", open_claim(wrong, None, lists), SUPPORT)
            if not bad.returncode or not all(tag in bad.stdout for tag in ("unsolved goals", "case.cpp:")):
                raise ValueError("missing source residual: " + bad.stdout[:400])
            metadata["controls"] = ["refutation", "wrong caller"]
        metadata["stage"] = "complete"
    finally:
        write(work / "result.json", metadata)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--variant", choices=["original", "gated", *IMPLEMENTATIONS, "all"], default="original")
    parser.add_argument("--family", choices=["unique", "list"], default="unique")
    parser.add_argument("--boundaries", action="store_true")
    parser.add_argument("--reduced", action="store_true",
                        help="only the all-zero gated list with reuse and two reversals")
    parser.add_argument("--unmerged", action="store_true",
                        help="reproduce the original depth-first gated list comparison")
    options = parser.parse_args()
    if (options.reduced or options.unmerged) and (options.family != "list" or options.variant != "gated"):
        parser.error("--reduced and --unmerged apply to --family list --variant gated")
    if options.reduced and options.boundaries:
        parser.error("--reduced selects one case")
    if options.family == "list" and options.variant not in ("original", "gated"):
        parser.error("list clients use the original IntList interface")
    folder = Path(mkdtemp(prefix="automatic-owner-")).resolve()
    print(folder, flush=True)
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    os.environ.setdefault("CXX", "g++")
    os.environ.setdefault("CLANGXX", "clang++-22" if shutil.which("clang++-22") else "clang++")
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(folder / "regressions")
    (folder / "regressions").mkdir()
    cli = Path(os.environ.get("THESEUS", ROOT / ".lake/build/bin/theseus"))
    os.environ["THESEUS"] = str(shutil.copy2(cli, folder / "theseus"))
    checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
    inputs = ([("reduced", "3-0-0", Case("list", 3, 0, 0))] if options.reduced
              else draws(options.family))
    if options.boundaries:
        inputs += [("edge", str(i), Case(options.family, *v)) for i, v in enumerate(BOUNDARIES[options.family])]
    if not inputs:
        parser.error("no cases requested")
    variants = ["original", *IMPLEMENTATIONS] if options.variant == "all" else [options.variant]
    tools = ["lean", "rustc", "cargo", os.environ["CXX"], os.environ["CLANGXX"]]
    write(folder / "inputs.json", dict(cases=[(k, p, asdict(c)) for k, p, c in inputs],
          variants=variants, unmerged=options.unmerged, revision=checked("git", "rev-parse", "HEAD").strip() if (ROOT / ".git").exists() else "archive",
          cli=sha256((folder / "theseus").read_bytes()).hexdigest(),
          versions={tool: checked(tool, "--version").splitlines()[0] for tool in tools}))
    failures = []
    for i, (kind, point, case) in enumerate(inputs):
        for variant in variants:
            name = f"{i:03d}-{variant}"
            try:
                exercise(folder / name, kind, point, case, variant, unmerged=options.unmerged)
                print(name, kind, point, case, "pass", flush=True)
            except Exception as error:
                print(name, kind, point, case, "FAIL", error, flush=True)
                failures.append(name)
    expected = len(inputs) * len(variants)
    write(folder / "summary.json", dict(total=expected, failures=failures))
    if failures:
        raise SystemExit(f"{len(failures)} of {expected} owner checks failed")
    print(expected, "automatic open clients, links, witnesses and inventories checked")


if __name__ == "__main__":
    main()
