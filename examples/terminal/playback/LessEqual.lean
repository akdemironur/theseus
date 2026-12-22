import Evidence

namespace App
open Theseus Framework Logic

theorem result : Claim program := by
  have run : observed program 7 7 1 := Playback.witness 200 (by decide +kernel)
  exact ⟨run,mismatch (by simp [allowed,Fits]) run (by unfold first answer; decide)⟩

end App
