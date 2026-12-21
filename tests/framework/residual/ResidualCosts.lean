import CommandCost
import ResidualOperations

/-! The three arms at each size share a quantified contract. The witness
specifies the executable procedure. Include inline table construction and
the proof of the defining equation in the compiled arm. -/
namespace ResidualCases.Measure
open Theseus Framework Framework.Residual Library.Queue

def short := (queueSites.drop 4).take 2

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Lean Elab Term in
elab "build_rows% " sites:term:arg : term <= ty => CommandCost.setup do
  let source ← `(cpp_residual% library $sites)
  elabTermAndSynthesize source ty

cost_theorem direct2 : ∃ run, Correct ``library library short run := by
  cpp_count_terms =>
    exact ⟨interpret library short, ResidualCases.direct rfl⟩

cost_theorem normalized2 : ∃ run, Correct ``library library short run := by
  cpp_share_terms =>
    exact ⟨interpret library short, ResidualCases.direct rfl⟩

cost_theorem compiled2 : ∃ run, Correct ``library library short run := by
  cpp_count_terms =>
    exact ⟨resumeAt (build_rows% short), ResidualCases.compiled rfl⟩

cost_theorem direct8 : ∃ run, Correct ``library library queueSites run := by
  cpp_count_terms =>
    exact ⟨interpret library queueSites, ResidualCases.direct rfl⟩

cost_theorem normalized8 : ∃ run, Correct ``library library queueSites run := by
  cpp_share_terms =>
    exact ⟨interpret library queueSites, ResidualCases.direct rfl⟩

cost_theorem compiled8 : ∃ run, Correct ``library library queueSites run := by
  cpp_count_terms =>
    exact ⟨resumeAt (build_rows% queueSites), ResidualCases.compiled rfl⟩

end ResidualCases.Measure
