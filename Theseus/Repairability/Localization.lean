import Theseus.Repairability.Request
import Theseus.Repairability.Pairs
import Theseus.Repairability.Finite
import Theseus.Repairability.SymbolicReplay
import Theseus.Repairability.Candidate

namespace Theseus.Repairability
open Lean (Json toJson)

/-- Order is fixed by the declaration list. Never discard a smaller
    choice by assuming monotonicity of an edit contract. -/
def choices : List String → List (List String)
  | [] => [[]]
  | x :: xs =>
    let ys := choices xs
    ys ++ ys.map (x :: ·)

theorem includesChoice {xs ys : List String} (h : xs.Sublist ys) : xs ∈ choices ys := by
  induction h with
  | slnil => simp [choices]
  | cons x _ ih => exact List.mem_append_left _ ih
  | cons_cons x _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem eachChoice {editOptions : List String} {P : List String → Prop}
    (h : ∀ sites ∈ choices editOptions, P sites) :
    ∀ sites : List String, sites.Sublist editOptions → P sites :=
  fun _ sub => h _ (includesChoice sub)

namespace Localization

abbrev RowResult := List String × Json

/-- Add a necessity clause to the concrete working replacement. The
    individual refutations are replayed in this single contract so even a
    dropped subset or a malicious summary cannot change its conclusion. -/
private def combined (r : Request) (rows : List RowResult) (keys : List String)
    (working : Json) : Json := Id.run do
  let lens := if r.memory.isSome then "memory.lens" else "scalarLens"
  let spec := ((str working "spec").replace "def Claim " "def Works ").replace "end App\n" "" ++
    "def editOptions : List String := " ++ reprStr r.names ++ "\n" ++
    "def mandatory : List String := " ++ reprStr keys ++ "\n" ++
    "def Claim (p : Program) : Prop :=\n" ++
    "  Works p ∧ editable.Sublist editOptions ∧\n" ++
    "  ∀ sites : List String, sites.Sublist editOptions →\n" ++
    "    (∀ k ∈ mandatory, k ∈ sites) ∨ Impossible p sites examples (" ++ lens ++
    " sites) allowed\nend App\n"
  let mut helpers := ""
  let mut steps := ""
  for (sites,res) in rows, i in [:rows.length] do
    steps := steps ++ "  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩\n"
    if keys.all sites.contains then
      steps := steps ++ "  · exact Or.inl (by decide +kernel)\n"
    else
      let name := "Omit" ++ toString i
      let part := (((str res "proof").splitOn "namespace App\n").getD 1 "").splitOn "end App\n"
      helpers := helpers ++ "namespace " ++ name ++ "\n" ++
        "def selected : List String := " ++ reprStr sites ++ "\n" ++
        "def Claim (p : Theseus.Program) := Impossible p selected examples (" ++ lens ++ " selected) allowed\n" ++
        part.headD "" ++ "end " ++ name ++ "\n\n"
      steps := steps ++ "  · exact Or.inr " ++ name ++ ".result\n"
  let proof := "import Theseus.Repairability.Localization\n" ++
    ((str working "proof").replace "theorem result : Claim" "theorem works : Works") ++
    "\nnamespace App\nopen Theseus.Repairability\nset_option maxRecDepth 30000\n" ++
    "set_option maxHeartbeats 80000000\n" ++ helpers ++
    "theorem result : Claim program := by\n" ++
    "  refine ⟨works, by decide +kernel, ?_⟩\n" ++
    "  apply eachChoice\n" ++
    "  rw [show choices editOptions = " ++ reprStr (rows.map Prod.fst) ++ " by decide +kernel]\n" ++
    steps ++ "  exact List.forall_mem_nil _\nend App\n"
  return working.mergeObj (obj [("spec",.str spec), ("proof",.str proof),
    ("requiredKeys",toJson keys),("universe",toJson r.names)])

def summarize (r : Request) (rows : List RowResult)
    (certify : List String → Json → Json) : Json := Id.run do
  let working := rows.findIdx fun (_,row) => str row "status" == "verified_repair"
  let keys := if working == rows.length then [] else
    r.names.filter fun k => rows.all (fun (ns,row) => ns.contains k || str row "status" == "impossible")
  let mut reports := #[]
  let mut lines := #[]
  for (sites,res) in rows, i in [:rows.length] do
    let row := if i == working && !keys.isEmpty then combined r rows keys res else certify sites res
    reports := reports.push row
    lines := lines.push s!"[{i}] {reprStr sites}  {str row "status"}"
  if !keys.isEmpty then
    lines := lines.push s!"Contract [{working}] proves a working selection and necessity of each listed key."
  let complete := rows.all (fun row => str row.2 "status" != "unknown")
  let message :=
    if working == 0 then "The unchanged program already satisfies the examples."
    else if working == rows.length then
      if complete then "Every selection is ruled out." else "No working selection certified. Some choices are unresolved."
    else if !complete then "Some choices are unresolved. The list of required keys can be incomplete."
    else if keys.isEmpty then "There are working selections with no common required declaration."
    else "Every working selection must include the listed declarations."
  return obj [("complete",toJson complete),("status",.str "analyzed"),("mandatory",toJson keys),("reports",.arr reports),
    ("universe",toJson r.names),("details",toJson lines),
    ("message",.str message)]

end Localization
end Theseus.Repairability
