"""Prove open clients against public range contracts on native source."""
from argparse import ArgumentParser
from dataclasses import asdict
import os
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic

from proof_campaign import ROOT, Case, checked, draws, translate, screen, check_axioms
from source_views import lean, setup, digest, write
from framework_measure import explicit_invocation
from range_proofs import source, observations, prediction
from framework_range import FIX, verify


def sample(c, kind):
    spec = prediction(c, kind)
    cpp, key, shape = source(c, kind, spec)
    # Keep all independently generated body choices. The caller now
    # observes the suffix and left endpoint between and after updates.
    body = cpp.split("int main()")[0]
    values = ", ".join(map(str, spec["inputs"]))
    end = len(spec["inputs"]) - 1
    name = f"apply_{c.n}_{c.shape}"
    guard = f"if (a[{end}] != 43) return 255;"
    lines = [f"int a[{end+1}] = {{{values}}};", "int retained = 5;"]
    for _ in spec["states"]:
        lines.extend([f"{name}(a + 1, {c.k});", guard])
    lines.append("return retained + a[1];")
    caller = "int main() {\n  " + "\n  ".join(lines) + "\n}\n"
    if any(state[-1] != 43 for state in spec["states"]):
        raise ValueError("broken suffix frame")
    spec["allowed"] = [5 + spec["states"][-1][1]]
    return spec, body + caller, key, shape


def fixture():
    original = (ROOT / "examples/library/reverse.cpp").read_text()
    cpp = original.split("int main()")[0] + (FIX / "range_overlap.cpp").read_text()
    xs = [4, 4, 8, 2, 12, 34]
    middle = list(reversed(xs[:4])) + xs[4:]
    after = middle[:2] + list(reversed(middle[2:]))
    spec = dict(inputs=xs, states=[middle, after], allowed=[after[0]+after[2]+after[5]])
    return spec, cpp, "_Z7reversePii", ("overlapping",)


def client(kind, key, answer):
    if kind == "reverse":
        module = "Theseus.Applications.ReversePublic"
        law = f'Library.Reverse.Spec program "{key}"'
    else:
        module = "Theseus.Framework.RangeClientMode"
        law = (f'Framework.Buffer.Contract program "{key}" (fun xs => xs.length ≤ 2147483647) '
               '(fun _ => 3) (fun xs => List.replicate xs.length 1)')
    return f"""import Program
import {module}
open Theseus Theseus.Logic
namespace Campaign
theorem useRange (spec : {law}) :
    VerifiedMain program (· = {answer}) (fun _ => False) := by
  cpp_client
end Campaign
"""


def controls(folder, record, code, key, answer):
    before, after = code.split("(spec : ")
    law = after.split(") :\n")[0]
    tests = [
        ("Wrong", code.replace(f"· = {answer}", f"· = {answer+1}"), ".post"),
        ("Missing", code.replace(key, "absent"), f"missing range contract for {key}"),
        ("Duplicate", before + f"(again : {law}) (spec : " + after, f"ambiguous range contract for {key}"),
    ]
    for module, bad, reason in tests:
        screen(bad)
        text = lean(folder, record, module, bad, status=1)
        if reason not in text or text.count("error: unsolved goals") != 1 or text.count("error:") != 1:
            raise ValueError(f"{module} failed for the wrong reason")


def check_adapter(folder, record):
    # Check the frozen symbolic Entry separately from both native callers.
    lean(folder, record, "Adapter", (FIX / "RangeOpen.lean").read_text())
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- Coverage follows")]
    report = """import Adapter
import Lean
import Theseus.Logic
open Lean Theseus Theseus.Logic
""" + traversal + """
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  clientBoundary [`Adapter]
  audit "frozen symbolic entry" [``checks.openClient]
    [``Library.Reverse.Client.caller,`Theseus.Library.Reverse.Client.Script,
     `Theseus.Library.Reverse.implementation,`Theseus.Applications.Range.caller,
     `Theseus.outcomes,`Theseus.run,`Theseus.explore,`Theseus.Steps,`Theseus.OutcomeOf,`Theseus.Reaches]
    [``Framework.Buffer.Caller.ClientPlan.call,``Framework.Buffer.Caller.ClientPlan.finish,
     ``Framework.Buffer.Caller.ClientPlan.guard,``Framework.Buffer.Caller.cleanup,
     ``Applications.Range.fromSpec,``Indexed.slice.split,``Indexed.slice.join]

namespace checks
#print axioms openClient
end checks
"""
    log = lean(folder, record, "AdapterAudit", report)
    if check_axioms(report, log, "checks") != 1:
        raise ValueError("missing adapter audit")


def link(folder, record, kind, answer, static):
    theorem = "Applications.Range.reverseNative" if kind == "reverse" else "Campaign.paintNative"
    source = f"""import Body
import Use
open Theseus Theseus.Logic
namespace Campaign
theorem linked : VerifiedMain program (· = {answer}) (fun _ => False) :=
  useRange {theorem}
end Campaign
"""
    screen(source)
    lean(folder, record, "Linked", source)
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- Coverage follows")]
    requirements = ("[``Framework.Buffer.Caller.Pointer.first]" if static else
                    "[``Framework.Buffer.Caller.ClientPlan.bind,``Framework.Buffer.Caller.ClientPlan.guard]")
    report = """import Linked
import Witness
import Lean
import Theseus.Logic
open Lean Theseus Theseus.Logic
""" + traversal + f"""
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let header := (← getEnv).header
  let prior := header.moduleNames.toList.filter fun m =>
    [`Theseus.Library,`Theseus.Applications,`Theseus.Trial].any (·.isPrefixOf m) &&
      ![`Theseus.Library.Reverse.ClientArray,`Theseus.Library.Reverse.Contract,
        `Theseus.Applications.ReversePublic].contains m
  importBarrier [`Use] (prior ++ [`Body,`Witness,`Linked,`Theseus.Logic.Witnesses])
  clientBoundary [`Use]
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.Steps,`Theseus.traverse,`Theseus.OutcomeOf,
    `Theseus.Reaches,`Theseus.Logic.Witnesses,`Theseus.Logic.adequacy]
  audit "open range use" [``Campaign.useRange] (``{theorem} :: banned)
    ([``Framework.Buffer.Caller.ClientPlan.call,``Framework.Buffer.Caller.finish,
      ``Framework.Buffer.Caller.Observe.cell,``Indexed.slice.split,``Indexed.slice.join,
      ``Indexed.retire_array] ++ {requirements})
  audit "both halves" [``Campaign.linked] banned [``{theorem},``Campaign.useRange]

namespace Campaign
theorem exactClient (o : Outcome) : OutcomeOf program o ↔ o = .normal {answer} :=
  ⟨linked.only,fun e => e.symm ▸ witness⟩
#print axioms useRange
#print axioms linked
#print axioms exactClient
end Campaign
"""
    log = lean(folder, record, "LinkAudit", report)
    if check_axioms(report, log, "Campaign") != 3:
        raise ValueError("incomplete caller audit")


def run(folder, c, point, kind):
    folder.mkdir()
    start = monotonic()
    record = dict(point=point, case=asdict(c) if c else dict(family="reverse"), kind=kind,
                  stage="prediction", automatic_client=False, assisted_body=True)
    try:
        spec, cpp, key, shape = sample(c, kind) if c else fixture()
        answer, = spec["allowed"]
        code = client(kind, key, answer)
        record.update(spec=spec, shape=shape, source_sha256=digest(cpp), key=key,
                      client_sha256=digest(code))
        write(folder / "input.json", record)
        (folder / "case.cpp").write_text(cpp)
        record["stage"] = "translation"
        record["program_sha256"] = digest(translate(folder, False))
        if c:
            record["stage"] = "execution"
            observations(folder, record)
        lean(folder, record, "Program")
        if not explicit_invocation(code, "Campaign.useRange", "client"):
            raise ValueError("expected the common invocation in an isolated caller")
        screen(code)
        lean(folder, record, "Use", code)
        if not c:
            controls(folder, record, code, key, answer)
            check_adapter(folder, record)
        verify(folder, record, kind, key)
        link(folder, record, kind, answer, not c)
        record.update(stage="pass", automatic_client=True)
    except Exception as error:
        record["error"] = str(error)
    record["elapsed"] = monotonic() - start
    write(folder / "result.json", record)
    print(folder.name, point, record["stage"], record.get("error", "")[:600], flush=True)
    return record


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--fixture", action="store_true", help="one deterministic overlapping range caller")
    args = cli.parse_args()
    work = Path(mkdtemp(prefix="theseus-range-clients-")).resolve()
    print(work, flush=True)
    if args.fixture:
        os.environ["THESEUS"] = str(Path(os.getenv("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve())
        tasks = [(None, "fixture", "reverse")]
    else:
        setup(work)
        checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
        (work / "regressions").mkdir()
        os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
        tasks = [(c, point, kind) for _, point, c in draws("reverse") for kind in ("paint", "reverse")]
    if not tasks:
        cli.error("empty selection")
    summary = dict(planned=[(asdict(c) if c else None, point, kind) for c, point, kind in tasks],
                   code={str(path.relative_to(ROOT)): digest(path.read_text()) for path in
                         (Path(__file__).resolve(), ROOT / "fuzz/range_proofs.py",
                          ROOT / "tests/framework_range.py", ROOT / "scripts/framework_measure.py")})
    write(work / "summary.json", summary)
    records = [run(work / f"{i:03d}-{kind}", c, point, kind)
               for i, (c, point, kind) in enumerate(tasks)]
    passed = sum(r["automatic_client"] for r in records)
    summary.update(passed=passed, failures=[r["point"] for r in records if not r["automatic_client"]],
                   sources=len({r["source_sha256"] for r in records if "source_sha256" in r}))
    write(work / "summary.json", summary)
    print(f"{passed}/{len(tasks)} automatic clients with assisted bodies and independent witnesses")
    if passed != len(tasks):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
