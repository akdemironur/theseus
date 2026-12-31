import Theseus.Terminal.Core

namespace Theseus.Terminal
open Lean

structure Template where
  spec : String
  proof : String
  report : Json
  review : List String

def draftMarker := "THESEUS_DRAFT"

-- Deliberately impossible. A new declaration has no default behavior.
def draft : Template := {
  spec := "import Imported\nimport Theseus.Behavior

namespace App
open Theseus

-- THESEUS_DRAFT
-- Define the allowed inputs and show that each admits a call.
-- State the return, permitted writes, preserved cells and lifetime events.
-- Require Behavior.MustReach for the selected symbol at every permitted order.
def Claim (p : Program) : Prop :=
  p.funcs.any (·.name == symbol) = true ∧ False

end App
"
  proof := "import Spec\nimport Theseus.Framework.Inspect

namespace App
theorem result : Claim program := by
  cpp_inspect

end App
"
  report := .null
  review := ["Replace the placeholder in Spec.lean and remove THESEUS_DRAFT before locking."]
}

/-- These two starting points keep the original statement bytes. The
    proof scripts still have to match the concrete translated body. -/
private def searchProof :=
  -- Share the loop proof. The archived contract has a different frame packaging.
  ((include_str "../../examples/pilots/lower_bound/Proof.lean").splitOn "theorem ready ").headD ""

def prepare (decl : Json) (contract : Option String) : IO Template := do
  let some name := contract | return draft
  let (header, proof, slots) ← match name with
    | "lower-bound" => pure (include_str "Search/LowerBound.lean.in",
        searchProof, 6)
    | "count-equal" => pure (include_str "Search/CountEqual.lean.in",
        include_str "Search/CountEqualProof.lean.in", 5)
    | _ => reject "invalid_input" "Choose --contract lower-bound or count-equal, or omit it to write a spec."
  let types := (rows decl "parameters").toList.map fun p => str p "type"
  let locals := (rows decl "occurrences").filter (str · "kind" == "VarDecl")
  unless (field decl "receiver").isNull && str decl "result" == "int" &&
      types == ["const int *", "int", "int"] && 3 + locals.size == slots do
    reject "unsupported" s!"{name} expects int(const int*, int, int) with {slots} private slots."
  let report := obj [("name", js name), ("roles", toJson ["data","length","key"]),
    ("parameters", field decl "parameters"), ("slots", toJson slots)]
  return ⟨header ++ include_str "Search/Claim.lean.in", proof ++ include_str "Search/Result.lean.in",
    report, [s!"Review {name} with arguments (data, length, key) and {slots} private slots.",
      "Read Spec.lean and check the proof against this body."]⟩

end Theseus.Terminal
