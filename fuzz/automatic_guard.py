"""Opt-in Ephyra checks for two Guard callers via cpp_client.

Both callers use the original generated integer domain, allocation-free
borrow, two incrementing argument expressions and one destructor event.
The second tests the restored referent against the caught value.
"""
from argparse import ArgumentParser
from dataclasses import asdict
from hashlib import sha256
import os
from pathlib import Path
import shutil
from tempfile import mkdtemp
from time import monotonic

from proof_campaign import (BOUNDARIES, Case, ROOT, check_axioms, checked, draws, execute,
                            lean, screen, translate, write)

HEADER = "examples/library/restore.hpp"
VARIANTS = ["original", "conditional"]


def problem(case, variant):
    spec = case.spec()
    n = case.n
    if variant == "original":
        prefix, main = case.render("source").split("int main()")
        if not prefix.strip():
            raise ValueError("expected the generated implementation")
        return f'#include "{HEADER}"\n\nint main()' + main, spec
    if variant != "conditional":
        raise ValueError(variant)
    # The handler sees the original value and a caught snapshot one higher.
    # Both the earlier reference expression and the later one are legal.
    count = 2
    returned = n + 1
    spec["allowed"] = [n + count, returned + n + count]
    return f"""#include "{HEADER}"

int main() {{
    int saved = {n};
    int counter = 0;
    try {{
        int outcome = attempt(saved, counter++, counter++);
        return outcome + saved + counter;
    }} catch (int exception) {{
        if (saved < exception) {{
            return saved + counter;
        }} else {{
            return 0;
        }}
    }}
}}
""", spec


def open_claim(a, b):
    return f"""import Program
import Theseus.Applications.RestoreDispatch

namespace Campaign
open Theseus Theseus.Framework.Resumption Theseus.Applications.Restoration

theorem client (api : AttemptAt program) :
    Prove program (fun w o => w = [Logic.Guard.event] ∧
      (o = .normal {a} ∨ o = .normal {b})) := by
  cpp_client
end Campaign
"""


def linkage(a, b):
    return f"""import Open
import Theseus.Applications.RecoverProvider
namespace Campaign
open Theseus Theseus.Framework.Resumption

theorem verified : Prove program (fun w o => w = [Logic.Guard.event] ∧
    (o = .normal {a} ∨ o = .normal {b})) :=
  client (Applications.Restoration.Header.provide program rfl)
end Campaign
"""


def record_proof(a, b):
    return f"""import Program
import Theseus.Applications.BranchWitness
namespace Campaign
open Theseus
set_option maxRecDepth 32768
theorem caught : OutcomeOf program (.normal {a}) :=
  initial_sound (fuel := 250) (by decide +kernel)
theorem returned : OutcomeOf program (.normal {b}) :=
  Applications.Reach.viaFork_sound (index := 3) (n := 250) (by decide +kernel)
end Campaign
"""


def audit(conditional):
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    branch = ",``Framework.Resumption.Complete.branch,``Source.Test.lt" if conditional else ""
    report = f"""import Link
import Witness
import Lean
open Lean Theseus Theseus.Logic

namespace Campaign
set_option maxHeartbeats 10000000
run_cmd Lean.Elab.Command.liftCoreM do
  let old := [`Theseus.Logic.RestoreMain,`Theseus.Logic.RestoreClient,`Theseus.Logic.RestoreResults,
    `Theseus.Logic.RestoreVerified,`Theseus.Logic.GuardActions,`Theseus.Logic.GuardLifecycle,
    `Theseus.Logic.GuardIris,`Theseus.Logic.Guard,`Theseus.Logic.Witnesses,
    `Theseus.Applications.RestoreActivated,`Theseus.Applications.RestoreAttempt,
    `Theseus.Applications.RestoreOpen,`Theseus.Applications.RecoverOpen,
    `Theseus.Applications.RestoreResults,`Theseus.Library.Guard.Recovered]
  let body := [`Theseus.Applications.RecoverContracts,`Theseus.Applications.RecoverActivated,
    `Theseus.Applications.RecoverProvider,`Theseus.Applications.RecoverLifecycle,
    `Theseus.Applications.RestoreContracts,`Theseus.Library.Guard.Library]
  importBarrier [`Open] (body ++ old ++ [`Link,`Witness,`Theseus.Applications.BranchWitness])
  importBarrier [`Link] (old ++ [`Witness,`Theseus.Applications.BranchWitness])
  importBarrier [`Witness] (body ++ old ++ [`Open,`Link,`Theseus.Applications.RestoreDispatch])
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.traverse,`Theseus.OutcomeOf,
    `Theseus.Logic.restore,`Theseus.Logic.adequacy,`Theseus.RollbackTrace.Walk]
  audit "open" [``client] (`Theseus.Applications.Restoration.Header :: banned)
    [``program,``Applications.Restoration.AttemptAt,``Applications.Restoration.applyAttempt,
     ``Arguments.call3,``Arguments.catchInt,``Arguments.endCaught,``Guard.event,``agreement{branch}]
  audit "link" [``verified] banned
    [``client,``Applications.Restoration.Header.implementation,``Applications.Restoration.Header.operation,
     ``Framework.Activation.Cleaning.explicit,``Framework.Dispose.explicit,``Framework.Write.spec]
  audit "witnesses" [``caught,``returned] [``wp,``VerifiedMain,``Segment]
    [``OutcomeOf,``initial_sound,``Applications.Reach.viaFork_sound]
#print axioms client
#print axioms verified
#print axioms caught
#print axioms returned
end Campaign
"""
    screen(report)
    return report.replace("namespace Campaign", traversal + "\nnamespace Campaign", 1)


def exercise(work, kind, point, case, variant):
    work.mkdir()
    (work / "examples/library").mkdir(parents=True)
    shutil.copy2(ROOT / HEADER, work / HEADER)
    cpp, spec = problem(case, variant)
    (work / "case.cpp").write_text(cpp)
    metadata = dict(kind=kind, point=point, case=asdict(case), variant=variant, spec=spec,
                    source=sha256(cpp.encode()).hexdigest(), times={}, stage="import")
    flags = ["--link", HEADER]
    try:
        program = translate(work, False, flags)
        metadata["program"] = sha256(program.encode()).hexdigest()
        metadata["stage"] = "execution"
        execute(work, spec["allowed"], metadata, link=flags)
        a, b = spec["allowed"]
        for name, content in (("Program", program), ("Open", open_claim(a, b)),
                              ("Link", linkage(a, b)), ("Witness", record_proof(a, b)),
                              ("Checks", audit(variant == "conditional"))):
            metadata["stage"] = name
            if name != "Checks":
                screen(content)
            start = monotonic()
            result = lean(ROOT, work, name, content, ROOT / ".lake/build/lib/lean")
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
    parser.add_argument("--boundaries", action="store_true")
    options = parser.parse_args()
    folder = Path(mkdtemp(prefix="automatic-guard-")).resolve()
    print(folder, flush=True)
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    os.environ.setdefault("CXX", "g++")
    os.environ.setdefault("CLANGXX", "clang++-22" if shutil.which("clang++-22") else "clang++")
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(folder / "regressions")
    (folder / "regressions").mkdir()
    cli = Path(os.environ.get("THESEUS", ROOT / ".lake/build/bin/theseus"))
    os.environ["THESEUS"] = str(shutil.copy2(cli, folder / "theseus"))
    checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
    inputs = draws("guard")
    if options.boundaries:
        inputs += [("edge", str(i), Case("guard", *v)) for i, v in enumerate(BOUNDARIES["guard"])]
    if not inputs:
        parser.error("no cases requested")
    tools = ["lean", "rustc", "cargo", os.environ["CXX"], os.environ["CLANGXX"]]
    write(folder / "inputs.json", dict(cases=[(k, p, asdict(c)) for k, p, c in inputs],
          variants=VARIANTS, revision=checked("git", "rev-parse", "HEAD").strip() if (ROOT / ".git").exists() else "archive",
          cli=sha256((folder / "theseus").read_bytes()).hexdigest(),
          versions={tool: checked(tool, "--version").splitlines()[0] for tool in tools}))
    failures = []
    for i, (kind, point, case) in enumerate(inputs):
        for variant in VARIANTS:
            name = f"{i:03d}-{variant}"
            try:
                exercise(folder / name, kind, point, case, variant)
                print(name, kind, point, case, "pass", flush=True)
            except Exception as error:
                print(name, kind, point, case, "FAIL", error, flush=True)
                failures.append(name)
    expected = len(inputs) * len(VARIANTS)
    write(folder / "summary.json", dict(total=expected, failures=failures))
    if failures:
        raise SystemExit(f"{len(failures)} of {expected} guard checks failed")
    print(expected, "automatic open clients, header links and paired witnesses checked")


if __name__ == "__main__":
    main()
