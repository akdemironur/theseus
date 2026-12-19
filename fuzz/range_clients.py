"""Prove open clients against public range contracts on native source."""
from argparse import ArgumentParser
from dataclasses import asdict
import os
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic

from comparison_cases import frozen, spec_hash
from proof_campaign import ROOT, Case, execute, checked, draws, translate, screen, check_axioms
from source_views import lean, setup, digest, write, run as run_command
from framework_measure import explicit_invocation
from range_proofs import source, observations, prediction
from framework_range import FIX, verify


def comparison(folder, record):
    """Independent launch domain, original witness cap and negative claims."""
    spec = record["spec"]
    answer, = spec["allowed"]
    code = f"""import Linked
import Theseus.Logic.Normal
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Reverse

def Domain (xs : List Int) (off n i : Nat) : Prop :=
  0 < xs.length ∧ xs.length ≤ 2147483647 ∧ off + n ≤ xs.length ∧ i < xs.length ∧
  2 + 2 * cost n ≤ 2^31 ∧ ∀ x ∈ xs, Fits x

theorem admissible : Domain {spec['inputs']} {spec['offset']} {spec['count']} {spec['index']} := by
  simp [Domain, cost, Fits]

theorem inhabited : ∃ xs lo n i, Domain xs lo n i := ⟨_, _, _, _, admissible⟩

theorem safe : NormalResult program {answer} := linked.normal

theorem reject_wrong_callee : ∀ d : Framework.Definition program, d.key ≠ "other" := by
  intro d h
  have found := d.found
  rw [h] at found
  cases found

#print axioms admissible
#print axioms inhabited
#print axioms safe
#print axioms reject_wrong_callee
end Campaign
"""
    screen(code)
    result = lean(folder, record, "Comparison", code)
    if check_axioms(code, result, "Campaign") != 4:
        raise ValueError("incomplete comparison audit")
    run_command(folder, record, "kernel", "lake", "env", "leanchecker", "Program", "Body", "Use",
                "Witness", "Audit", "Linked", "LinkAudit", "Comparison",
                env=dict(os.environ, LEAN_PATH=str(folder)))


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


def link(folder, record, kind, answer, static, direct=False):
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
    if direct:
        requirements = "[``Framework.Buffer.Caller.Pointer.literal]"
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


def run(folder, c, point, kind, direct=False, negative=False):
    folder.mkdir()
    start = monotonic()
    record = dict(point=point, case=asdict(c) if c else dict(family="reverse"), kind=kind,
                  stage="prediction", automatic_client=False, assisted_body=True)
    try:
        if direct:
            spec, cpp, key, shape = c.spec(), c.render("source"), "_Z7reversePii", c.structure()
            record.update(spec_sha256=spec_hash(spec), structure_sha256=digest(shape))
        else:
            spec, cpp, key, shape = sample(c, kind) if c else fixture()
        answer, = spec["allowed"]
        code = client(kind, key, answer)
        record.update(spec=spec, shape=shape, source_sha256=digest(cpp), key=key,
                      client_sha256=digest(code))
        write(folder / "input.json", record)
        (folder / "case.cpp").write_text(cpp)
        record["stage"] = "translation"
        record["program_sha256"] = digest(translate(folder, negative))
        if c:
            record["stage"] = "execution"
            if direct:
                execute(folder, spec["allowed"], record, nodes=10_000_000)
            else:
                observations(folder, record)
        lean(folder, record, "Program")
        if not explicit_invocation(code, "Campaign.useRange", "client"):
            raise ValueError("expected the common invocation in an isolated caller")
        screen(code)
        lean(folder, record, "Use", code)
        if not c or negative:
            controls(folder, record, code, key, answer)
        if not c:
            check_adapter(folder, record)
        verify(folder, record, kind, key, original=direct)
        link(folder, record, kind, answer, not c, direct)
        if direct:
            comparison(folder, record)
            record.update(controls=["wrong_cell_result", "wrong_callee"] +
                          (["missing", "duplicate", "stale_source", "edited_id"] if negative else []))
        record.update(stage="pass", automatic_client=True)
    except Exception as error:
        record["error"] = str(error)
    record["elapsed"] = monotonic() - start
    write(folder / "result.json", record)
    print(folder.name, point, record["stage"], record.get("error", "")[:600], flush=True)
    return record


def main():
    cli = ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--frozen", action="store_true", help="the 20 byte-identical reverse rows")
    mode.add_argument("--direct", action="store_true", help="new draws from the launch generator")
    cli.add_argument("--point", help="restrict --frozen to one SEED:INDEX or edge-INDEX")
    mode.add_argument("--fixture", action="store_true", help="one deterministic overlapping range caller")
    args = cli.parse_args()
    if args.point and not args.frozen:
        cli.error("--point requires --frozen")
    direct = args.frozen or args.direct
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
        if args.frozen:
            tasks = [(c, key, "reverse") for c, key in frozen("reverse", args.point)]
        else:
            kinds = ("reverse",) if direct else ("paint", "reverse")
            tasks = [(c, point, kind) for _, point, c in draws("reverse") for kind in kinds]
    if not tasks:
        cli.error("empty selection")
    summary = dict(selection=vars(args), planned=[(asdict(c) if c else None, point, kind) for c, point, kind in tasks],
                   code={str(path.relative_to(ROOT)): digest(path.read_text()) for path in
                         (Path(__file__).resolve(), ROOT / "fuzz/range_proofs.py",
                          ROOT / "fuzz/proof_reverse.py", Path(__file__).resolve().with_name("comparison_cases.py"),
                          ROOT / "verification/draws.tsv",
                          ROOT / "tests/framework_range.py", ROOT / "scripts/framework_measure.py")})
    write(work / "summary.json", summary)
    records = [run(work / f"{i:03d}-{kind}", c, point, kind, direct,
                   direct and (point.endswith(":0") or i == 0))
               for i, (c, point, kind) in enumerate(tasks)]
    passed = sum(r["automatic_client"] for r in records)
    summary.update(passed=passed, failures=[r["point"] for r in records if not r["automatic_client"]],
                   shapes=len({r["structure_sha256"] for r in records if "structure_sha256" in r}),
                   sources=len({r["source_sha256"] for r in records if "source_sha256" in r}))
    write(work / "summary.json", summary)
    print(f"{passed}/{len(tasks)} automatic clients with assisted bodies and independent witnesses")
    if passed != len(tasks):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
