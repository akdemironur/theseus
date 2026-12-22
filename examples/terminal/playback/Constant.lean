import Evidence

namespace App
open Theseus Framework Framework.Buffer.Scalar Logic

theorem zero : Contract program symbol layout allowed (fun _ => 3) (fun _ _ => 0) := by
  cpp_scalar_enter selected
  intro c key valid room
  cpp_scalar_body
  cpp_scalar_run

theorem result : Claim program := by
  have run : observed program 1 2 0 := Playback.witness 200 (by decide +kernel)
  refine ⟨consequence (by decide : 3 ≤ 6) zero ?_,run,mismatch Audit.contractGap.1 run Audit.contractGap.2.2⟩
  intro xs key
  simp [weak]

end App
