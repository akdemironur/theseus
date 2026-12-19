"""Opt-in Ephyra tests for integer propagation across noexcept boundaries."""
from argparse import ArgumentParser
from dataclasses import asdict
import os
from pathlib import Path
from tempfile import mkdtemp

from proof_campaign import BINARY, BOUNDARIES, ROOT, Case, checked, draws, screen, translate
from scalar_comparison import compile_module
from source_views import check_axioms, digest, run, setup, write

# Link the same C++ source with an observer in a separate translation unit.
# 254 is outside all generated return values. It says nothing about the
# model's choice of termination message or which local objects it retires.
MARKER = """#include <exception>
#include <cstdlib>
namespace {
auto install = std::set_terminate([] { std::_Exit(254); });
}
"""
MESSAGE = "exception escaped a non-throwing function"


def prediction(c, ctor, strict):
    c.spec()
    value = c.n if ctor else c.n + 1
    answer = value + c.n if ctor else value
    if not 1 <= answer <= 252:
        raise ValueError("expected a normal byte result distinct from the termination marker")
    return dict(payload=value, normal=answer, strict=strict,
                output=f"terminate {MESSAGE}" if strict else f"ok {answer}",
                native=254 if strict else answer)


def source(c, ctor, strict):
    name = f"guard{c.n}"
    scope = c.n % 3
    gap = "\n" * (1 + c.n % 5)
    policy = "noexcept" if strict else "noexcept(false)"
    call = "signal(code);"
    if ctor:
        wrapper = f"""struct {name} {{
    explicit {name}(int code) {policy} {{ {call} }}
    ~{name}() {{}}
}};"""
        invoke = f"{name} pending(tag);"
        payload, result = "value", "error + tag"
    else:
        wrapper = f"void {name}(int code) {policy} {{ {call} }}"
        invoke = f"{name}(tag);"
        payload, result = "value + 1", "error"
    body = "{" * scope + f"throw {payload};" + "}" * scope
    return f"""void signal(int value) {{ {body} }}{gap}{wrapper}

int main() {{
    int tag = {c.n};
    try {{
        {invoke}
        return 0;
    }} catch (int error) {{
        return {result};
    }}
}}
"""


def modules(spec, ctor):
    n, z = spec["payload"], spec["normal"]
    strict = spec["strict"]
    policy = f'.stopped "{MESSAGE}"' if strict else f".caught {z}"
    normal, stopped = f".normal {z}", f'.terminated "{MESSAGE}"'
    good, bad = (stopped, normal) if strict else (normal, stopped)
    Q = "fun _ => False" if strict else f"· = {z}"
    T = f'· = "{MESSAGE}"' if strict else "fun _ => False"
    yield "Proof", f"""import Program
import Theseus.Framework.BoundaryMode

open Theseus.Framework.Boundary
namespace Campaign
theorem claim : Verified program {n} ({policy}) := by
  cpp_boundary
end Campaign
"""
    yield "Witness", f"""import Program
import Theseus.Examples

open Theseus
namespace Campaign
theorem reached : OutcomeOf program ({good}) :=
  initial_sound (fuel := 180) (by decide +kernel)
end Campaign
"""
    yield "Result", f"""import Proof
open Theseus Theseus.Logic
namespace Campaign
theorem verified : VerifiedMain program ({Q}) ({T}) :=
  claim.main rfl
end Campaign
"""
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- Coverage follows")]
    needed = ["Path.call", "Path.raise", "Path.leave"]
    needed += ["Path.blocked"] if strict else ["Path.handled", "Returned.done", "Arguments.endCaught"]
    if ctor:
        needed.append("Path.construct")
        if not strict:
            needed.append("Path.abort")
    report = f"""import Result
import Witness
import Lean

open Lean Theseus Theseus.Logic Theseus.Framework.Boundary
namespace Campaign
theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = {good} := by
  refine ⟨fun h => ?_,fun eq => eq.symm ▸ reached⟩
  have ok := verified.outcome h
  cases o <;> first | contradiction | exact congrArg _ ok

theorem rejected : ¬ OutcomeOf program ({bad}) :=
  fun h => by cases (exactResult _).mp h

run_cmd Lean.Elab.Command.liftCoreM do
  let fixed := [`Theseus.Applications.StopProof,`Theseus.Applications.StopExact,
    `Theseus.Applications.StopWitness,`Theseus.Applications.AbortExact]
  importBarrier [`Proof,`Result] (`Witness :: `Theseus.Examples :: fixed)
  importBarrier [`Witness] (`Proof :: `Result :: `Theseus.Framework.BoundaryMode :: fixed)
  clientBoundary [`Proof,`Result]
  let blocked := [`Theseus.run,`Theseus.traverse,`Theseus.explore,`Theseus.RollbackTrace.record,
    ``Reaches,``OutcomeOf,``RollbackTrace.Walk,`Theseus.Lifetime,`Theseus.Applications,`Campaign.reached]
  audit "source" [``claim] blocked [``program,{','.join('``' + name for name in needed)}]
  audit "result" [``verified] blocked [``claim,``Path.wp,``Verified.main,``wp]
  audit "witness" [``reached] [``Segment,``wp,`Theseus.Framework] [``program,``initial_sound]
  audit "safety and reachability" [``exactResult,``rejected] [] [``verified,``reached,``adequacy]
#print axioms claim
#print axioms verified
#print axioms reached
#print axioms exactResult
#print axioms rejected
end Campaign
"""
    screen(report)
    yield "Audit", report.replace("namespace Campaign", traversal + "\nnamespace Campaign", 1)


def exercise(work, kind, point, case, ctor, strict, lean_path):
    work.mkdir()
    record = dict(origin=kind, point=point, case=asdict(case), constructor=ctor,
                  strict=strict, stage="prediction")
    try:
        spec = record["spec"] = prediction(case, ctor, strict)
        cpp = source(case, ctor, strict)
        (work / "case.cpp").write_text(cpp)
        record.update(stage="import", source=digest(cpp))
        program = translate(work, False)
        cli = os.environ["THESEUS"]
        fixed = run(work, record, "fixed", cli, "case.cpp", status=5 if strict else 0)
        expected = spec["output"] + "\n"
        if fixed != expected:
            raise ValueError(f"expected {expected}, got {fixed}")
        result = run(work, record, "search", cli, "--all", "--nodes", "2000",
                     "--fuel", "200", "case.cpp")
        if result != "complete\n" + expected:
            raise ValueError(f"unexpected exploration {result}")
        (work / "marker.cpp").write_text(MARKER)
        observations = run(work, record, "native", BINARY, "native", "case.cpp", "marker.cpp")
        if list(map(int, observations.splitlines())) != [spec["native"]] * 4:
            raise ValueError(f"unexpected native results {observations}")
        for name, text in (("Program", program), *modules(spec, ctor)):
            output = compile_module(work, record, name, text, lean_path)
        if check_axioms(text, output, "Campaign") != 5:
            raise ValueError("incomplete audit")
        record["stage"] = "complete"
    except Exception as exc:
        record["error"] = str(exc)
        raise
    finally:
        write(work / "result.json", record)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--boundaries", action="store_true")
    args = parser.parse_args()
    work = Path(mkdtemp(prefix="theseus-boundary-")).resolve()
    print(work, flush=True)
    setup(work)
    (work / "regressions").mkdir()
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
    checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
    inputs = draws("guard")
    if args.boundaries:
        inputs += [("edge", str(i), Case("guard", *v)) for i, v in enumerate(BOUNDARIES["guard"])]
    if not inputs:
        parser.error("no input cases")
    lean_path = checked("lake", "env", "printenv", "LEAN_PATH").strip()
    plan = dict(inputs=[(k, p, asdict(c)) for k, p, c in inputs], planned=4*len(inputs),
                script=digest(Path(__file__).read_text()), passed=0, failures=[])
    write(work / "summary.json", plan)
    for i, (kind, point, case) in enumerate(inputs):
        for ctor in (False, True):
            for strict in (False, True):
                name = f"{i:03d}-{'ctor' if ctor else 'call'}-{'stop' if strict else 'catch'}"
                try:
                    exercise(work / name, kind, point, case, ctor, strict, lean_path)
                    print(name, kind, point, case.n, "pass", flush=True)
                    plan["passed"] += 1
                except Exception as error:
                    print(name, kind, point, case.n, "FAIL", error, flush=True)
                    plan["failures"].append(name)
                write(work / "summary.json", plan)
    if plan["passed"] != plan["planned"]:
        raise SystemExit("incomplete boundary campaign")


if __name__ == "__main__":
    main()
