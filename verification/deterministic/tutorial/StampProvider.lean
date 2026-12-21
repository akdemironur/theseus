import StampSpec
import StampModel
import StampHeader

namespace Stamp
open Theseus Framework Framework.Buffer Framework.Invoke

def selected := cpp_select% (definition library "_Z5stampPii")
def signature : Signature := ⟨[(.ptr .int, false), (.int, false)], .void, true, false⟩
theorem signatureOK : selected.signature = signature := rfl

theorem install {p : Program} (link : Header.Linked library p) : API p := by
  constructor
  fail_if_success (cpp_countdown (selected.link link) using (model 7); done)
  apply Buffer.implement (selected.link link) (by rfl) (by rfl) (by rfl)
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)
  case' base => try (intros; cpp_range_pure)
  intro input xs size domain room
  cpp_vc_run
  cpp_vc_loop (cpp_select% (Definition.position (selected.link link) 0))
    using ((model 6).loop xs) xs.length
  cpp_vc_auto
  · exact ((model 6).start xs).symm
  · intro j bound
    simp only [Countdown.loop] at *
    cpp_vc_run
  · rintro (_|j) bound active
    · exact absurd active (Nat.lt_irrefl _)
    simp only [Countdown.loop] at *
    cpp_vc_run
    all_goals try solve | rw [Countdown.width]; omega
    cpp_vc_next j
    cpp_vc_auto
    cpp_goal "next.footprint"
    fail_if_success (cpp_replay "next.footprint" => exact (model 7).step xs j bound)
    cpp_replay "next.footprint" => exact (model 6).step xs j bound
  · intro j _ stop
    change j = 0 at stop
    subst j
    cpp_vc_run
    exact ⟨⟨_,rfl⟩,rfl,(model 6).finish xs⟩

end Stamp
