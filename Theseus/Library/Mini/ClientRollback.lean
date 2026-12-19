import Theseus.Library.Mini.ClientAttempt

/-! The first two elements retain their identities through both failed
reserves. Successful return restores both failure settings and retains
the original vector budget together with the exact destruction count. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {c : Views} {g : File} {d : Owners} {q : State} {m : Memory}
  {γ : GName} {p : Program} {k : Code} {w : Word} {Φ : Post} {R : Assertion} {a : Input}

theorem rollbackRule (spec : Spec p c) (ok : Valid g a)
    (h : Frame c g d none q m) (pair : Pair a q)
    (ord : Object.Ordinary k) (free : Free k) (room : m.blocks.size ≤ 83)
    (next : ∀ ptr out word, Frame c g d (some ptr) q out → out.blocks.size ≤ 153 →
      heap γ out ∗ c.loan γ d q (unlimited a.afterMove) ∗ R ∗ ptr.rights γ ⊢
        wp p (.live k [] out) word Φ) :
    heap γ m ∗ c.loan γ d q (unlimited 1) ∗ R ⊢
      wp p (.live ((rollback g a).map Instr.exec ++ k) [] m) w Φ := by
  obtain ⟨x,view,val⟩ := pair.first
  have small := ok.prefixSize
  have copyFits : Fits a.copies := by unfold Fits; omega
  have allocationFits : Fits (a.placeholders+1 : Nat) := by unfold Fits; omega
  have disabled : Fits (-1) := by unfold Fits; decide
  unfold rollback
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  refine Saved.captureFirst spec ok h view ?_ (by omega) ?_
  · exact ord
  intro m₁ h₁ s₁
  apply setCounter spec ok h₁ (literal copyFits) copyFits
  intro m₂ h₂ s₂
  refine copyAttemptRule spec ok h₂ pair (x := x) rfl view ?_ ?_ (by omega) ?_
  · exact ord
  · exact free
  intro m₃ w₃ h₃ s₃
  apply setCounter spec ok h₃ negative disabled
  intro m₄ h₄ s₄
  apply setCounter spec ok h₄ (literal allocationFits) allocationFits
  intro m₅ h₅ s₅
  refine moveAttemptRule spec ok h₅ pair (x := x) rfl view val ?_ ?_ (by omega) ?_
  · exact ord
  · exact free
  intro m₆ w₆ h₆ s₆
  apply setCounter spec ok h₆ negative disabled
  intro out last size
  exact next _ _ _ last (by omega)

end Theseus.Library.Mini.Caller
