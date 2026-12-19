"""Development checks for independent interfaces and symbolic operation laws."""
from argparse import ArgumentParser
import json
from pathlib import Path
import shutil

import framework_evaluate as E
from evaluation_smoke import rejects
from framework_measure import ROOT, check, read, write
from framework_stress import sources

CONTRACT = """import Theseus.Framework
namespace Stress
open Theseus Theseus.Logic

class Shift where
  delta : Int
  nonneg : 0 ≤ delta

instance unitShift : Shift := ⟨1,Int.zero_le_ofNat 1⟩

def Tick [s : Shift] (p : Program) : Prop :=
  ∀ x : Int, Fits x → Fits (x + s.delta) →
    cpp_ref p "adjust" [x ↦ x + s.delta] returns (x + s.delta)

def Pay (p : Program) : Prop :=
  ∀ x : Int, Fits x → Fits ((x+3)*2) →
    cpp_ref p "award" [x ↦ x + 3] returns ((x + 3) * 2)

inductive Chain (p : Program) : Nat → Int → Int → Prop where
  | stop (x) : Chain p 0 x x
  | next {n x y z} : (cpp_ref p "adjust" [x ↦ y] returns y) → Chain p n y z → Chain p (n+1) x z

end Stress
"""
LAW = """import Contract
namespace Stress
open Theseus Theseus.Logic

theorem compose [s : Shift] {p : Program} (tick : Tick p) (n : Nat) (x : Int)
    (fits : Fits x) (top : Fits (x + (n : Int) * s.delta)) :
    Chain p n x (x + (n : Int) * s.delta) := by
  induction n generalizing x with
  | zero => simpa using Chain.stop (p := p) x
  | succ n ih =>
    have ok := s.nonneg
    have tail := Int.mul_nonneg (a := (n : Int)) (by omega) ok
    have step : x + ((↑(n+1) : Int) * s.delta) = x + s.delta + (n : Int) * s.delta := by
      rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
      omega
    rw [step] at top ⊢
    have room : Fits (x + s.delta) := by unfold Fits at *; omega
    exact .next (tick x fits room) (ih _ room top)
end Stress
"""
BONUS = """import Library
import Theseus.Framework
namespace Stress
open Theseus Theseus.Logic
theorem bonus {p : Program} (link : Header.Linked library p) (x : Int)
    (fit : Fits x) (doubled : Fits ((x+3)*2)) :
    cpp_ref p "award" [x ↦ x+3] returns ((x+3)*2) := by
  cpp_verify using link
end Stress
"""
CALLER = """import Contract
import Program
namespace Stress
open Theseus Theseus.Logic
theorem caller (tick : Tick program) (pay : Pay program) :
    VerifiedMain program (· = 42) (fun _ => False) := by
  cpp_client
end Stress
"""


def multiple():
    data, _, _ = sources("updates", 1)
    example = ROOT / "examples/library"
    # Two previously used reference functions. Keep the original observation.
    program = (example / "points.cpp").read_text().replace("award.hpp", "both.hpp")
    program = program.replace("int score = 11;", "int score = 10;\n  int first = adjust(score);")
    src = {"award.hpp": (example / "award.hpp").read_text(), "adjust.hpp": data["adjust.hpp"],
           "both.hpp": '#include "adjust.hpp"\n#include "award.hpp"\n',
           "case.cpp": program, "Contract.lean": CONTRACT,
           "Wrong.lean": CALLER.replace("· = 42", "· = 43")}
    proof = {"Proof": data["Proof.lean"].replace("(fit :", "(_fit :"), "Bonus": BONUS,
             "Compose": LAW, "Caller": CALLER}
    groups = {
        "Contract": dict(role="contract", instances=["unitShift"]),
        "Proof": dict(role="body", name="provider", requires=["Theseus.Logic.Source.Updates.inc"],
                      type='∀ {p : Program}, Header.Linked library p → ∀ x : Int, Fits x → Fits (x+1) → '
                           'cpp_ref p "adjust" [x ↦ x+1] returns (x+1)'),
        "Bonus": dict(role="body", name="bonus", requires=["Theseus.Framework.Definition.refSpec"],
                      type='∀ {p : Program}, Header.Linked library p → ∀ x : Int, Fits x → Fits ((x+3)*2) → '
                           'cpp_ref p "award" [x ↦ x+3] returns ((x+3)*2)'),
        "Compose": dict(role="law", name="compose", requires=["Stress.Tick", "Stress.Chain.next"],
                        type="∀ [s : Shift] {p : Program}, Tick p → ∀ (n : Nat) (x : Int), Fits x → "
                             "Fits (x + (n : Int) * s.delta) → Chain p n x (x + (n : Int) * s.delta)"),
        "Caller": dict(role="client", name="caller", requires=["Stress.unitShift", "Stress.Tick",
                       "Stress.Pay", "Theseus.Logic.Source.Resume.call"],
                       type="Tick program → Pay program → VerifiedMain program (· = 42) (fun _ => False)"),
        "Wrong": dict(role="control", expect=["case «case.cpp:", "Int.ofNat 43"])}
    return (dict(id="Pair", family="reference", shape="two providers", answer=42,
                 source="points.cpp development variation plus framework_stress.adjust",
                 header=["Library", "library", "both.hpp"], program=["Program", "program", "case.cpp"]),
            src, proof, groups, "import Proof\nimport Bonus", "caller (provider header) (bonus header)")


def observation():
    example = ROOT / "tests/framework"
    src = {file: (example / file).read_text() for file in ("thermometer.hpp", "thermometer.cpp")}
    src["Contract.lean"] = """import Theseus.Framework.Automatic.Observation
namespace Stress
open Theseus Theseus.Framework.Automatic
@[cpp_ledger] def register {p : Program} {k : String} {v : Int} (s : Observation p k v) : Provider p Empty :=
  Observation.alone s
end Stress
"""
    claim = 'Framework.Automatic.Observation program (cpp_select% (Framework.select program_declarations (.free "sample"))).key 37'
    proof = {"Proof": """import Library
import Theseus.Framework.Automatic.Observation
import Theseus.Framework
namespace Stress
open Theseus Theseus.Framework Theseus.Framework.Automatic
def selected := cpp_select% (select library_declarations (.free "sample"))
theorem operation {p : Program} (link : Header.Linked library p) : Observation p selected.key 37 := by
  apply Observation.constant (selected.link link) <;> rfl
end Stress
""", "Caller": f"""import Contract
import Program
import Theseus.Framework
namespace Stress
open Theseus
theorem caller (credit : {claim}) : Framework.Automatic.Complete program 37 := by
  cpp_client
end Stress
"""}
    src["Wrong.lean"] = proof["Caller"].replace("Complete program 37", "Complete program 36")
    groups = {
        "Contract": dict(role="contract"),
        "Proof": dict(role="body", name="operation", requires=["Theseus.Framework.Automatic.Observation.constant"],
                      type="∀ {p : Program}, Header.Linked library p → Framework.Automatic.Observation p selected.key 37"),
        "Caller": dict(role="client", name="caller", judgment="complete",
                       requires=["Theseus.Framework.Automatic.Observation.frame","Theseus.Framework.Automatic.Run.raise"],
                       type=claim + " → Framework.Automatic.Complete program 37"),
        "Wrong": dict(role="control", expect=["36"])}
    return (dict(id="Thermometer", family="observation", shape="sample twice and catch", answer=37,
                 source="tests/framework/Reading.lean",
                 header=["Library", "library", "thermometer.hpp", "--declarations"],
                 program=["Program", "program", "thermometer.cpp", "--declarations"]),
            src, proof, groups, "import Proof", "(caller (operation header)).verified")


def sample(root):
    source, proofs = root / "source", root / "proofs"
    cases, plan = [], {}
    for case, src, proof, groups, imports, link in [multiple(), observation()]:
        name, answer = case["id"], case["answer"]
        inputs, files = source / name, proofs / name
        inputs.mkdir(parents=True)
        files.mkdir(parents=True)
        data, _, _ = sources("updates", 1)
        body, safety = data["Link.lean"].split("theorem safe")
        proof["Link"] = (body.replace("import Proof", imports).replace("caller (provider header)", link)
                         .replace("· = 1", f"· = {answer}") + "end Stress\n")
        proof["Safety"] = ("import Link\nnamespace Stress\nopen Theseus.Logic\ntheorem safe" +
                           safety.replace("program 1", f"program {answer}"))
        proof["Witness"] = data["Witness.lean"].replace(".normal 1", f".normal {answer}")
        groups.update(Link=dict(role="link", name="linked"), Safety=dict(role="safety", name="safe"),
                      Witness=dict(role="witness", name="witness"))
        for filename, text in src.items():
            (inputs / filename).write_text(text)
        for mod, text in proof.items():
            (files / (mod + ".lean")).write_text(text)
        plan[name] = {mod: "interactive" for mod in proof}
        plan[name]["Caller"] = "contract"
        if name == "Pair":
            plan[name].update(Bonus="specifications", Proof="specifications", Compose="lemmas")
        write(inputs / "oracle.json", dict(allowed=[answer]))
        case.update(groups=groups, spec="Contract.lean", oracle="oracle.json", namespace="Stress")
        cases.append(case)
    write(source / "cases.json", dict(round="development", cases=cases))
    write(proofs / "plan.json", plan)


def exercise(root):
    frozen, attempt, results = root / "frozen", root / "attempt", root / "results"
    E.freeze(root / "source", frozen)
    E.prepare(frozen, root / "proofs", attempt)

    # Reject uncharged public instances, an omitted composition obligation and
    # any additional mathematical help under the contract-only label.
    for label in ("instance", "omit", "assistance"):
        altered = root / label
        shutil.copytree(attempt, altered)
        if label == "instance":
            manifest = altered / "sources/cases.json"
            data = read(manifest)
            del data["cases"][0]["groups"]["Contract"]["instances"]
            manifest.write_text(json.dumps(data))
        elif label == "omit":
            schedule = altered / "proofs/plan.json"
            plan = read(schedule)
            del plan["Pair"]["Compose"]
            schedule.write_text(json.dumps(plan))
        else:
            caller = altered / "proofs/Pair/Caller.lean"
            caller.write_text("import Compose\n" + caller.read_text())
        rejects(lambda: E.inventory(altered), label)

    completed = E.run(attempt, results, True)
    check(completed == E.run(attempt, results, False), "retained report")
    print({k: v for k, v in completed.items() if k != "records"})
    check(completed["complete"] == completed["automatic_bodies"] == completed["automatic_clients"] == 2,
          "expected two direct clients and only two direct bodies")
    check(completed["roles"]["law"] == 1 and completed["outcomes"]["matched control"] == 2,
          "missing law or negative control")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    root = args.directory.resolve()
    sample(root)
    if args.test:
        exercise(root)
