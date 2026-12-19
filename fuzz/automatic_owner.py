"""Opt-in replay of the Unique grammar with strict cpp_client and optional composition.

For each Ephyra draw the public source and expected result determine the open
claim. The same caller can include a pure second library in the result. It adds
five to the observed payload in either operand order, preserving ownership
and disposal inventory. The largest return is 240 + 7 + 5, within one byte.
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

SUPPORT = ROOT / ".lake/build/lib/lean"
LIB = Path(__file__).resolve().parents[1] / "examples/library"
IMPLEMENTATIONS = {"base": "single", "combined": "summed"}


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


def open_claim(answer, mixed):
    interface = "import Theseus.Framework.Automatic.Observation\n" if mixed else ""
    target = 'def award := cpp_select% (select program_declarations (.free "bonus"))\n' if mixed else ""
    credit = " (credit : Observation program award.key 5)" if mixed else ""
    return f"""import Program
import Theseus.Applications.OwnerRegistration
{interface}
namespace Campaign
open Theseus Theseus.Library.Unique Theseus.Framework Theseus.Framework.Automatic
{target}
theorem client {{V : View}} (owners : Spec program V){credit} :
    Complete program {answer} := by
  cpp_client
end Campaign
"""


def linkage(answer, implementation):
    body = "import Theseus.Applications.Credit\n" if implementation else ""
    credit = f" (Applications.Credit.{implementation} award rfl)" if implementation else ""
    return f"""import Open
import Theseus.Applications.Owner
{body}
namespace Campaign
open Theseus Theseus.Library.Unique
theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : Logic.VerifiedMain program (· = {answer}) (fun _ => False) :=
  (client (Applications.Owner.implementation header){credit}).verified
end Campaign
"""


def record_proof(library, answer):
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


def audit(library, answer, implementation):
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    op = ", ``Framework.Automatic.Observation.silent, ``Framework.Automatic.computeAdd" if implementation else ""
    body = f", ``Applications.Credit.{implementation}" if implementation else ""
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
    `Theseus.Library.Unique.Implementation,`Theseus.Library.Unique.Link,`Theseus.Library.Unique.Results]
  let privateModules := header.moduleNames.toList.filter fun m =>
    m.toString.startsWith "Theseus.Applications.Owner" && ![
      `Theseus.Applications.OwnerRegistration,`Theseus.Applications.OwnerLedger,
      `Theseus.Applications.OwnerMethod,`Theseus.Applications.OwnerObserve,
      `Theseus.Applications.OwnerUpdate,`Theseus.Applications.OwnerDeclare,
      `Theseus.Applications.OwnerTransfer].contains m
  importBarrier [`Open] (privateModules ++ old ++ [`Witness,`Link,`Theseus.Applications.Credit,
    `Theseus.Library.Unique.Library,`Theseus.Library.Unique.Layout,`Theseus.Library.Unique.Record])
  importBarrier [`Link] (`Witness :: old)
  importBarrier [`Witness] [`Open,`Link,`Theseus.Applications.Owner,`Theseus.Applications.OwnerRegistration]
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.traverse,`Theseus.OutcomeOf,
    `Theseus.Library.Unique.implementation,`Theseus.Library.Unique.Caller,`Theseus.Library.Unique.Client,
    `Theseus.Logic.adequacy,`Theseus.RollbackTrace.Walk]
  audit "open" [``client] (`Theseus.Applications.Owner :: `Theseus.Applications.Credit :: banned)
    [``program,``Library.Unique.Spec,``Applications.Owning.read,``Applications.Owning.cleanup,
     ``Framework.Automatic.Frame.update{op}]
  audit "link" [``verified] banned
    [``client,``header,``Applications.Owner.implementation,``Framework.Automatic.Complete.verified{body}]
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


def exercise(work, kind, point, case, variant):
    work.mkdir()
    implementation = IMPLEMENTATIONS.get(variant)
    library = Payment(case.shape, case.n, case.k) if implementation else case.library()
    spec = library.spec()
    answer, = spec["allowed"]
    cpp = library.source()
    storage = work / "examples/library"
    storage.mkdir(parents=True)
    shutil.copy2(ROOT / HEADER, work / HEADER)
    nested = []
    header = HEADER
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
        execute(work, spec["allowed"], metadata, link=link)
        for name, content in (("Program", program), ("Open", open_claim(answer, implementation)),
                              ("Link", linkage(answer, implementation)),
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
        metadata["stage"] = "complete"
    finally:
        write(work / "result.json", metadata)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--variant", choices=["original", *IMPLEMENTATIONS, "all"], default="original")
    parser.add_argument("--boundaries", action="store_true")
    options = parser.parse_args()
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
    inputs = draws("unique")
    if options.boundaries:
        inputs += [("edge", str(i), Case("unique", *v)) for i, v in enumerate(BOUNDARIES["unique"])]
    if not inputs:
        parser.error("no cases requested")
    variants = ["original", *IMPLEMENTATIONS] if options.variant == "all" else [options.variant]
    tools = ["lean", "rustc", "cargo", os.environ["CXX"], os.environ["CLANGXX"]]
    write(folder / "inputs.json", dict(cases=[(k, p, asdict(c)) for k, p, c in inputs],
          variants=variants, revision=checked("git", "rev-parse", "HEAD").strip() if (ROOT / ".git").exists() else "archive",
          cli=sha256((folder / "theseus").read_bytes()).hexdigest(),
          versions={tool: checked(tool, "--version").splitlines()[0] for tool in tools}))
    failures = []
    for i, (kind, point, case) in enumerate(inputs):
        for variant in variants:
            name = f"{i:03d}-{variant}"
            try:
                exercise(folder / name, kind, point, case, variant)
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
