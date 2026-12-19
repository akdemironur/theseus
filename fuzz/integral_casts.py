"""Opt-in Ephyra signed and unsigned conversion checks.

Draw a positive stride from the existing Guard input domain. Use both
a wrapping reference update at an int boundary and a const method with
an output reference. The two contracts are open over arbitrary values.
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

VARIANTS = ["reference", "method"]


def problem(case, variant):
    case.spec()
    n = case.n
    operator = "+" if n % 2 else "-"
    if variant == "reference":
        # Independent arithmetic oracle, reduced into the signed interval.
        start = 2147483647 if n % 2 else -2147483648
        result = ((start + (n if n % 2 else -n)) + 2**31) % 2**32 - 2**31
        header = f"""#pragma once
inline int translate(int& value) {{
    value = static_cast<int>(static_cast<unsigned>(value) {operator} {n}u);
    return value;
}}
"""
        cpp = f"""#include "numeric.hpp"
int main() {{
    int index = {start};
    int updated = translate(index);
    return updated == index && index == {result} ? {n} : 0;
}}
"""
        model = (f"(if x > {2147483647-n} then x+{n}-4294967296 else x+{n})"
                 if n % 2 else f"(if x < {-2147483648+n} then x-{n}+4294967296 else x-{n})")
        return header, cpp, dict(start=start, result=result, model=model, delta=n, allowed=[n])
    if variant != "method":
        raise ValueError(variant)
    start = 1-2*n if n % 2 else 0
    result = start + (n if n % 2 else -n)
    truth = int(result + n != 0)
    header = f"""#pragma once
struct Counter {{
    int delta;
    int apply(int& result) const noexcept {{
        result = static_cast<int>(static_cast<unsigned long>(result) {operator}
                                  static_cast<unsigned long>(delta));
        return static_cast<int>(static_cast<bool>(static_cast<long>(result) + {n}L));
    }}
}};
"""
    cpp = f"""#include "numeric.hpp"
int main() {{
    Counter gauge{{{n}}};
    int reading = {start};
    int active = gauge.apply(reading);
    return reading == {result} && active == {truth} ? {n+1} : 0;
}}
"""
    return header, cpp, dict(start=start, result=result, model=f"(x{operator}y)",
                             truth=truth, delta=n, allowed=[n+1])


def modules(variant, spec):
    answer, = spec["allowed"]
    model = spec["model"]
    n = spec["delta"]
    if variant == "reference":
        body = f"""theorem operation {{p : Program}} (linked : Header.Linked library p)
    {{x : Int}} (fits : Fits x) : Write p "translate" x {model} {model} := by
  cpp_verify using linked"""
        link = f"""theorem applied {{x : Int}} (fits : Fits x) :
    RefSpec program "translate" x {model} {model} :=
  fun γ i k vs m a g _ => (operation link fits).spec γ i k vs m a g"""
        requires = "``Definition.write,``Integral.Reader.scalar,``Write"
    else:
        body = f"""def method := cpp_select% (select library_declarations (.method "Counter" "apply"))
def delta := cpp_select% (field library_declarations "Counter" "delta")
theorem operation {{p : Program}} (linked : Header.Linked library p)
    (c : Projection) (a : Addr) (g : Nat) {{x y : Int}} (fits : Fits {model}) :
    Output (method.link linked) (delta.link linked) c a g y x {model}
      (if {model} = -{n} then 0 else 1) := by
  cpp_verify"""
        link = f"""theorem applied (c : Projection) (a : Addr) (g : Nat)
    {{x y : Int}} (fits : Fits {model}) :
    Output (method.link link) (delta.link link) c a g y x {model}
      (if {model} = -{n} then 0 else 1) :=
  operation link c a g fits"""
        requires = "``Output.prove,``Integral.Reader.places,``Integral.toBool"
    yield "Body", f"""import Header
import Theseus.Framework.IntegralMode
import Theseus.Framework.Method

namespace Campaign
open Theseus Theseus.Framework Theseus.Logic
{body}
end Campaign
"""
    yield "Link", f"""import Body
import Program
namespace Campaign
open Theseus Theseus.Framework Theseus.Logic
theorem link : Header.Linked library program := by
  constructor <;> first | rfl | decide
{link}
end Campaign
"""
    yield "Witness", f"""import Program
import Theseus.Examples
namespace Campaign
open Theseus
theorem reached : OutcomeOf program (.normal {answer}) :=
  initial_sound (fuel := 200) (by decide +kernel)
end Campaign
"""
    source = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = source[source.index("private def dependencies"):source.index("/-- Coverage follows")]
    checks = f"""import Link
import Witness
import Theseus.Logic.Action
import Lean
open Lean Theseus Theseus.Framework Theseus.Logic

namespace Campaign
set_option maxHeartbeats 2000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  importBarrier [`Body] [`Program,`Witness,`Link,`Theseus.Applications.AdjustCode,`Theseus.Applications.AdvanceCode]
  importBarrier [`Link] [`Witness]
  importBarrier [`Witness] [`Body,`Link,`Theseus.Framework.IntegralMode]
  clientBoundary [`Body]
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.traverse,`Theseus.Applications,``Reaches,``OutcomeOf]
  audit "conversion" [``operation] banned
    [``library,``Integral.Width.conversion,``Integral.Width.arithmetic_ok,``Integral.Reader.cast,
     ``Integral.Reader.binary,``Eval.binary,{requires}]
  audit "deployment" [``applied] banned [``operation,``link,``program]
  audit "witness" [``reached] [``operation,``wp,``Segment] [``program,``initial_sound]
#print axioms operation
#print axioms applied
#print axioms reached
end Campaign
"""
    screen(checks)
    yield "Checks", checks.replace("namespace Campaign", traversal + "\nnamespace Campaign", 1)


def exercise(work, kind, point, case, variant):
    work.mkdir()
    header, cpp, spec = problem(case, variant)
    (work / "numeric.hpp").write_text(header)
    (work / "case.cpp").write_text(cpp)
    metadata = dict(kind=kind, point=point, case=asdict(case), variant=variant, spec=spec,
                    source=sha256(cpp.encode()).hexdigest(), header=sha256(header.encode()).hexdigest(),
                    times={}, stage="import")
    flags = ["--link", "numeric.hpp"]
    try:
        program = translate(work, False, flags)
        metadata["program"] = sha256(program.encode()).hexdigest()
        command = [os.environ["THESEUS"], "import", "numeric.hpp", "Header.lean", "--name",
                   "Campaign.library", "--library", "--declarations"]
        checked(*command, "--write", cwd=work)
        checked(*command, cwd=work)
        library = (work / "Header.lean").read_text()
        if metadata["header"] not in library:
            raise ValueError("stale library")
        metadata["stage"] = "execution"
        execute(work, spec["allowed"], metadata, link=flags)
        for name, content in (("Header", library), ("Program", program), *modules(variant, spec)):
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
    folder = Path(mkdtemp(prefix="integral-casts-")).resolve()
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
        raise SystemExit(f"{len(failures)} of {expected} conversion checks failed")
    print(expected, "open conversion proofs, links and independent witnesses checked")


if __name__ == "__main__":
    main()
