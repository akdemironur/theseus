import Spec

namespace App
open Theseus Framework Framework.Buffer.Scalar Logic

/-- Project an exact function contract to the caller's requested property. -/
theorem consequence {slots : Nat} {f : List Int → Int → Int} {post : List Int → Int → Int → Prop}
    (bound : slots ≤ 6)
    (provider : Contract program symbol layout allowed (fun _ => slots) f)
    (law : ∀ xs key, post xs key (f xs key)) :
    Query program post := by
  intro c key valid room i k vs order stack args
  obtain ⟨fits,out,keep,run⟩ := provider c key valid (by dsimp; omega) i k vs order stack args
  exact ⟨_,_,out,fits,law _ _,bound,keep,run⟩

/-- Refute only a postcondition that this concrete permitted execution violates. -/
theorem mismatch {x key z : Int} {post : List Int → Int → Int → Prop}
    (valid : allowed [x] key) (run : observed program x key z)
    (violated : ¬post [x] key z) : ¬ Query program post := by
  intro claim
  obtain ⟨v,_,_,_,law,_,_,path⟩ := claim (Playback.singleton x) key valid
    (by change 2 + 6 ≤ 2^31; decide) Playback.site [] [] [0,1,2]
    [.num key,.num 1,.ptr ⟨1,0⟩] rfl
  have same := Outcome.normal.inj (Playback.returns run path)
  subst v
  exact violated law

theorem nonempty : allowed [7] 7 := by simp [allowed,Fits]

/-- A caller using only the weak law cannot distinguish the wrong index. -/
theorem Audit.contractGap : allowed [1] 2 ∧ weak [1] 2 0 ∧ ¬first [1] 2 0 := by
  simp [allowed,Fits,weak,first,answer]

theorem Audit.sortedLoss : ([0,0] : List Int).Pairwise (· ≤ ·) ∧
    ¬ ([0,0] : List Int).Perm [2,1] := by
  refine ⟨by simp,fun h => ?_⟩
  have := h.mem_iff.mp (by decide : (0 : Int) ∈ [0,0])
  simp at this

end App
