import Theseus.Logic.MainMode
import Theseus.Logic.Programs

/-! This caller only needs a contract at the call-site argument. -/
namespace Theseus.Logic

theorem reference_client (spec : BumpSpec reference) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  have update : cpp_ref reference "bump" [40 ↦ 41] returns 41 :=
    fun γ i k vs m a g _ => spec γ i k vs m a g 40 (by cpp_range) (by decide)
  cpp_main
  cpp_local x
  cpp_use update
  cpp_finish

end Theseus.Logic
