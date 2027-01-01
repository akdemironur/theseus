import Spec
import Theseus.Framework.UnaryCall
import Theseus.Logic.SegmentSound

namespace App
open Theseus Framework Logic

theorem body : Unary.Contract program symbol allowed (fun x => .num (x + 3)) 1 := by
  refine Unary.implement (ret := .int) rfl rfl (by decide) ?_
  intro x _ valid m a param load
  refine Eval.add rfl (fun _ _ => rfl) ?_ Eval.lit ?_
  · exact Eval.cast (Eval.var param) (by decide) load
  · unfold Fits
    unfold allowed at valid
    omega

theorem retired {m out : Memory} (frame : Unary.Preserves m out 1) :
    out = { m with blocks := m.blocks.push none } := by
  have blocks : out.blocks = m.blocks.push none := by
    apply Array.ext_getElem?
    intro j
    have size := frame.size
    rcases Nat.lt_trichotomy j m.blocks.size with old | rfl | beyond
    · rw [← frame.same j old, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt old)]
    · rw [frame.visible.retired _ (Nat.le_refl _) (by omega), Array.getElem?_push_size]
    · rw [Array.getElem?_eq_none (by omega),
        Array.getElem?_eq_none (by rw [Array.size_push]; omega)]
  have scopes := frame.visible.scopes
  cases out
  congr

theorem result : Claim program := by
  refine ⟨by unfold allowed; decide, ⟨{}, rfl, by decide, by decide⟩, ?_⟩
  intro x valid m entry i k vs
  have fits : Fits x := by unfold Fits; unfold allowed at valid; omega
  obtain ⟨out, frame, run⟩ := body x fits valid m entry.1 entry.2.1 entry.2.2 i k vs
  exact ⟨_, out, ⟨rfl, retired frame⟩, run.sound⟩

end App
