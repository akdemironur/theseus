"""Opt-in Ephyra tests of construction failure, generated proofs and catch state.

Reuse the Guard integer draw only. For each draw, move the throw before
the first successful publication, between members, then after both.
"""
from argparse import ArgumentParser
from dataclasses import asdict
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
from tempfile import mkdtemp
from time import monotonic

from proof_campaign import (BOUNDARIES, Case, ROOT, check_axioms, checked, draws, execute,
                            lean, screen, translate, write)

VARIANTS = ["first", "between", "last"]


def problem(case, variant):
    case.spec()  # validate the input domain before constructing our own specification
    n = case.n
    error = 1 + n % 9
    prefix = "Checkpoint early; "
    leading = "early(slot), "
    earlier = ["Checkpoint"]
    lost = ["Cancel", "Bundle"]
    restored = n
    if variant == "first":
        leading = prefix = ""
        earlier = []
        restored = 177
    if variant == "last":
        later, tail, fail = "Overwrite", "", f"throw {error};"
        earlier.insert(0, later)
        lost = ["Bundle"]
    else:
        later, tail, fail = "Cancel", ", untouched(slot)", ""
    dormant = " Checkpoint untouched;" if tail else ""
    cpp = f"""struct Checkpoint {{
    int& ref;
    explicit Checkpoint(int& slot) : ref(slot) {{}}
    ~Checkpoint() {{ ref = {n}; }}
}};

struct Overwrite {{
    int& cell;
    explicit Overwrite(int& value) : cell(value) {{}}
    ~Overwrite() noexcept(false) {{ cell = {n + 1}; }}
}};

struct Cancel {{
    explicit Cancel(int& slot) {{ throw {error}; }}
    ~Cancel() {{}}
}};

struct Bundle {{
    {prefix}{later} later;{dormant}
    explicit Bundle(int& slot) : {leading}later(slot){tail} {{ {fail} }}
    ~Bundle() {{}}
}};

int main() {{
    int counter = 177;
    try {{
        Bundle group(counter);
        return 0;
    }} catch (int why) {{
        return why + counter;
    }}
}}
"""
    return cpp, dict(entered=earlier, failed=lost, restored=restored, thrown=error,
                     allowed=[restored + error])


def modules(spec):
    n = spec["allowed"][0]
    entered = json.dumps(spec["entered"])
    lost = json.dumps(spec["failed"])
    yield "Proof", f"""import Program
import Theseus.Framework.FailedMode

namespace Campaign
open Theseus.Framework.Failure
theorem rollback : Verified program ⟨{entered},{lost},{spec["restored"]},{n}⟩ := by
  cpp_unwind
end Campaign
"""
    yield "Witness", f"""import Program
import Theseus.Examples

namespace Campaign
open Theseus
set_option maxRecDepth 32768
theorem reached : OutcomeOf program (.normal {n}) :=
  initial_sound (fuel := 250) (by decide +kernel)
end Campaign
"""
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- Coverage follows")]
    retirement = ",``Build.publish,``Retire.explicit,``Dispose.explicit" if spec["entered"] else ""
    report = f"""import Proof
import Witness
import Lean
open Lean Theseus Theseus.Logic Theseus.Framework Theseus.Framework.Failure

namespace Campaign
theorem exactSet (o : Outcome) : OutcomeOf program o ↔ o = .normal {n} :=
  ⟨rollback.main.only,fun eq => eq.symm ▸ reached⟩

set_option maxHeartbeats 2000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let old := [`Theseus.Applications.AbortChild,`Theseus.Applications.AbortBody,
    `Theseus.Applications.AbortWitness,`Theseus.Applications.AbortExact,
    `Theseus.LifetimeFailure,`Theseus.LifetimeResults,`Theseus.Logic.Witnesses]
  importBarrier [`Proof] (`Witness :: `Theseus.Examples :: old)
  importBarrier [`Witness] (`Proof :: `Theseus.Framework.FailedMode :: old)
  clientBoundary [`Proof]
  audit "handler" [``rollback] [`Theseus.run,`Theseus.traverse,`Theseus.explore,
      ``Reaches,``OutcomeOf,``RollbackTrace.Walk,`Theseus.Lifetime,`Theseus.Applications]
    [``program,``Build.raise,``Unwind.abort,``Pending.checked,``Aborted.resume,``Aborted.excluded,
     ``Handler.ready,``Action.use,``agreement,``Arguments.catchInt{retirement}]
  audit "reachability" [``reached] [``Segment,``wp,`Theseus.Framework] [``program,``initial_sound]
  audit "result" [``exactSet] [] [``rollback,``reached,``adequacy]
#print axioms rollback
#print axioms reached
#print axioms exactSet
end Campaign
"""
    screen(report)
    yield "Checks", report.replace("namespace Campaign", traversal + "\nnamespace Campaign", 1)


def exercise(work, kind, point, case, variant):
    work.mkdir()
    cpp, spec = problem(case, variant)
    (work / "case.cpp").write_text(cpp)
    metadata = dict(kind=kind, point=point, case=asdict(case), variant=variant, spec=spec,
                    source=sha256(cpp.encode()).hexdigest(), times={}, stage="import")
    try:
        program = translate(work, False)
        metadata["program"] = sha256(program.encode()).hexdigest()
        metadata["stage"] = "execution"
        execute(work, spec["allowed"], metadata)
        for name, content in (("Program", program), *modules(spec)):
            metadata["stage"] = name
            if name != "Checks":
                screen(content)
            start = monotonic()
            result = lean(ROOT, work, name, content, ROOT / ".lake/build/lib/lean")
            metadata["times"][name] = monotonic() - start
            if result.returncode:
                raise ValueError(f"{name}.log\n{result.stdout[:1200]}")
        if check_axioms(content, result.stdout, "Campaign") != 3:
            raise ValueError("incomplete reports")
        metadata["stage"] = "complete"
    finally:
        write(work / "result.json", metadata)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--boundaries", action="store_true")
    options = parser.parse_args()
    folder = Path(mkdtemp(prefix="member-unwind-")).resolve()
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
        raise SystemExit(f"{len(failures)} of {expected} construction checks failed")
    print(expected, "automatic unwind proofs and independent witnesses checked")


if __name__ == "__main__":
    main()
