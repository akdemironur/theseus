import Search

namespace App
open Theseus Framework Logic

/-- Bounds allow this abstract exit. The strong invariant excludes it. -/
theorem Audit.abstractExit :
    allowed [7] 7 ∧ (0 ≤ (1 : Nat) ∧ 1 ≤ (1 : Nat) ∧ 1 ≤ [7].length) ∧
    ¬ (1 : Nat) < 1 ∧ ¬ first [7] 7 1 ∧ ¬ (search [7] 7).valid (1,1,0) := by
  simp [allowed,Fits,first,answer,search]

theorem result : Claim program := by
  have law := consequence (by decide : 6 ≤ 6) provider
    (post := first) (fun _ _ => rfl)
  exact ⟨law,Playback.witness 200 (by decide +kernel),Playback.witness 200 (by decide +kernel),
    Playback.witness 200 (by decide +kernel),caller law⟩

end App
