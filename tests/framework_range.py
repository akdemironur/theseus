"""Check the range rules on a native import and replay incomplete VCs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import sys

ROOT = Path(__file__).resolve().parents[1]
FIX = ROOT / "tests/framework"
sys.path.insert(0, str(ROOT / "fuzz"))
from proof_campaign import check_axioms, screen, translate
from source_views import lean


def replay(folder, record, code, label, suffix, conclusion):
    """Retain the failed invocation as well as its machine-readable goals."""
    screen(code)
    text = lean(folder, record, label, code, status=1)
    rows = [json.loads(line) for line in text.splitlines() if line.startswith('{"assumptions":')]
    errors = [line for line in text.splitlines() if "error:" in line]
    if not errors or any("error: unsolved goals" not in line for line in errors):
        raise ValueError(f"unexpected failure in {label}: {errors}")
    if not any(suffix in row["case"] and conclusion in row["goal"] and row["assumptions"]
               for row in rows):
        raise ValueError(f"wrong residual for {label}: {rows}")
    record.setdefault("residuals", {})[label] = rows


def controls(folder, record, body):
    # An upper bound on the unprocessed suffix is needed both for signed
    # subtraction and for access to the current cell.
    weak = body[:body.index("    have cell")]
    weak = weak.replace("valid k := k ≤ xs.length", "valid _ := True", 1)
    weak = weak.replace("  · exact Nat.le_refl _", "  · trivial", 1)
    weak += """    cpp_range_run
    cpp_range_if (1 < k+1)
    cpp_range_report
end Campaign
"""
    replay(folder, record, weak, "Weak", ".index.«case.cpp:", "(blank xs (k + 1)).length")
    short = body[:body.index("  cpp_range_loop")].replace("(fun _ => 3)", "(fun _ => 2)")
    replay(folder, record, short + "  cpp_range_report\nend Campaign\n", "Short",
           ".room.«case.cpp:", "c.caller.blocks.size + 2 < 2 ^ 31")
    one = body.replace("    all_goals\n", "    case positive =>\n", 1)
    one = one[:one.index("  rintro k _ done")] + "    cpp_range_report\nend Campaign\n"
    replay(folder, record, one, "OneBranch", "negative", "∃ t,")


def audit(kind, answer, check_controls):
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    result = "Campaign.paintNative" if kind == "paint" else "Applications.Range.reverseNative"
    required = ("[``Framework.Buffer.Runs.branch,``Framework.Buffer.Runs.localWrite,"
                "``Campaign.blankStep,``Campaign.tintStep]" if kind == "paint" else
                "[``Applications.Range.sweep,``Library.Reverse.Invariant.step]")
    extra = "import Refute\n" if check_controls else ""
    verdict = "#print axioms badPreservation\n" if check_controls else ""
    return "import Body\nimport Witness\nimport Lean\n" + extra + """
open Lean Theseus Theseus.Logic
""" + traversal + f"""
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let header := (← getEnv).header
  let prior := header.moduleNames.toList.filter fun m =>
    [`Theseus.Library, `Theseus.Trial, `Theseus.Applications].any (·.isPrefixOf m) &&
      ![`Theseus.Library.Reverse.Contract,`Theseus.Library.Reverse.Invariant,
        `Theseus.Applications.Reverse].contains m
  importBarrier [`Body] (prior ++ [`Witness, `Refute, `Theseus.Logic.Witnesses])
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.Steps,`Theseus.traverse,
    `Theseus.OutcomeOf,`Theseus.Reaches,`Theseus.Logic.Witnesses,`Theseus.Logic.adequacy]
  for m in header.moduleNames, data in header.moduleData do
    if m == `Body then
      audit s!"all helpers in {{m}}" (data.constants.toList.map (·.name)) banned []
  audit "unbounded range proof" [``{result}] banned
    ([``Campaign.program,``Framework.definition,``Framework.Buffer.implement,
      ``Framework.Buffer.Runs.annotate,``Framework.Buffer.Runs.write,``Framework.Buffer.Read.atIndex,
      ``Framework.Buffer.Frame.restore,``Indexed.wp_call2,``Indexed.slice.update] ++ {required})
  audit "separate witness" [``Campaign.witness] [``VerifiedMain,``wp,``{result}]
    [``OutcomeOf,``Library.Execution.witness]
  audit "wrong outcome" [``Campaign.rejected] [``{result}] [``Campaign.witness,``VerifiedMain.only]

namespace Campaign
example : OutcomeOf program (.normal {answer}) := witness
theorem bodyAudit : type_of% (@{result}) := @{result}
#print axioms bodyAudit
#print axioms witness
#print axioms rejected
{verdict}end Campaign
"""


def proof(kind, key):
    if kind == "paint":
        return (FIX / "Paint.lean").read_text().replace("_Z5paintPii", key)
    body = (ROOT / "Theseus/Applications/ReverseNative.lean").read_text()
    body = body.replace("import Theseus.Library.Reverse.Program", "import Program")
    return body.replace("definition program ", "definition Campaign.program ").replace(
        "Spec program ", "Spec Campaign.program ").replace("_Z7reversePii", key)


def verify(folder, record, kind, key, check_controls=False, original=False):
    answer, = record["spec"]["allowed"]
    lean(folder, record, "Program")
    body = proof(kind, key)
    screen(body)
    if check_controls:
        controls(folder, record, body)
    lean(folder, record, "Body", body)
    if check_controls:
        lean(folder, record, "Refute", (FIX / "RangeControl.lean").read_text())
    # Fresh environment for the execution witness, never supplied to Body.
    budget = ("set_option maxRecDepth 32768 in\nset_option maxHeartbeats 4000000 in"
              if original else "set_option maxRecDepth 65536")
    witness = f"""import Program
import Theseus.Library.Execution
import Theseus.Logic.WP
open Theseus Theseus.Logic
namespace Campaign
{budget}
theorem witness : OutcomeOf program (.normal {answer}) :=
  Library.Execution.witness {500 if original else 2000} (by decide +kernel)
theorem rejected : ¬ VerifiedMain program (· = {answer + 1}) (fun _ => False) := by
  intro bad
  have eq := Outcome.normal.inj (bad.only witness)
  exact (by decide : ({answer} : Int) ≠ {answer + 1}) eq
end Campaign
"""
    screen(witness)
    lean(folder, record, "Witness", witness)
    code = audit(kind, answer, check_controls)
    screen(code.split("set_option maxHeartbeats 25000000")[-1])
    result = lean(folder, record, "Audit", code)
    if check_axioms(code, result, "Campaign") != 3 + int(check_controls):
        raise ValueError("missing axiom audit")
    record["audited"] = True


if __name__ == "__main__":
    os.environ["THESEUS"] = str(Path(os.getenv("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve())
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / "case.cpp").write_bytes((FIX / "paint.cpp").read_bytes())
        translate(folder, False)
        record = {"spec": {"allowed": [20]}}
        verify(folder, record, "paint", "_Z5paintPii", True)
        print("two passes, both branches, 3 residuals and invariant refutation checked")
