import TemplateErase
import EraseHelperRun

/-! The Countdown decides what every concrete store must contain.
The Facts argument supplies the additional numeric and ranking proof.
Neither is given a proof of the range contract. -/
namespace Theseus.Tests.InferWipe
open Framework Framework.Propagation Buffer Invoke _root_.Erase Templates Logic

def plan (arm : Facts .erase) (model : Countdown) (xs : List Int) : Buffer.Loop Nat :=
  { valid := fun k => k ≤ xs.length ∧ arm.valid (Templates.Erase.view xs k)
    slots := fun _ => 2
    locals := fun k => [k]
    data := model.image xs
    rank := fun k => rank (Templates.Erase.view xs k) }

theorem run (arm : Facts .erase) (model : Countdown)
    (zeroAt : ∀ xs j, model.point xs j = 0)
    (allZero : ∀ xs, model.result xs = List.replicate xs.length 0) :
    Templates.Erase.Goal := by
  cpp_range_enter target
  intro c xs length ok room
  cpp_vc_run
  cpp_vc_loop sweep using (plan arm model xs) xs.length
  cpp_vc_auto
  · exact ⟨Nat.le_refl _,Templates.Erase.init _ _⟩
  · exact (model.start xs).symm
  · intro k bound
    simp only [plan] at *
    cpp_vc_run
    simp only [rank,Templates.Erase.view]
    omega
  · rintro (_|k) bound active
    · simp [plan,rank,Templates.Erase.view] at active
    simp only [plan] at *
    obtain ⟨le,before⟩ := bound
    obtain ⟨after,less⟩ := Templates.Erase.advance arm xs k le before
    have writeCell := model.step xs k le
    rw [zeroAt] at writeCell
    cpp_vc_run
    cpp_replay "index.pure.bound" => rw [model.width]; omega
    cpp_vc_next k
    cpp_vc_auto
    all_goals first
      | exact ⟨by omega,after⟩
      | exact less
      | exact writeCell
  intro k bound done
  simp only [plan,rank,Templates.Erase.view] at done bound
  have zero : k = 0 := by omega
  subst k
  cpp_vc_run
  exact ⟨⟨_,rfl⟩,rfl,(model.finish xs).trans (allZero xs)⟩

theorem realize (law : EraseHelper.Law) (arm : Facts .erase) : Templates.Erase.Goal :=
  run arm (EraseHelper.model law) (fun _ _ => rfl) (fun _ => rfl)

def Main := VerifiedMain program (· = 17) (fun _ => False)

end Theseus.Tests.InferWipe
