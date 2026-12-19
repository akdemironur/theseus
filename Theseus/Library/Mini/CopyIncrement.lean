import Theseus.Library.Mini.CopyFailure

/-! The iteration's local block has no pending cleanup after append.
The increment belongs only to the successful path. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

variable {p : Program} {m mid : Memory} {s t : Site} {q u : State} {j : Nat} {b : Budget}
  {x : Item} {k : Code} {vs : Stack}

def next (m : Memory) (j i : Nat) := put m ⟨j,0⟩ (index i) (.num (i+1 : Nat))

theorem increment (slot : Slot mid ⟨j,0⟩ (index u.size) 0 .int .live (.num u.size))
    (name : mid.lookup "d20" = .ok (.loc ⟨j,0⟩)) (room : u.size < limit) :
    Exec p Source.copyInc mid (next mid j u.size) := by
  have fits : Fits ((u.size : Int)+1) := by unfold Fits; unfold limit at room; omega
  have one : Eval p (.lit (Source.info "70:12") 1) mid (.num 1) mid := Eval.lit
  have left : Eval p (Source.variableAt "70:7" "d20" .int) mid (.loc ⟨j,0⟩) mid := Eval.var name
  have step := eval_increase (i := Source.info "70:7" .int .lvalue) rfl one left slot fits
  rw [show (u.size : Int)+1 = ((u.size+1 : Nat) : Int) by simp] at step
  exact Exec.discard step

theorem inc (f : Frame m s q t u j b) (borrow : q.Borrow u.size x)
    (change : Added m.enter mid 7 (u.touches t) (Append.nextItem m x).owns)
    (ready : Ready mid t (u.push (Append.nextItem m x)))
    (paid : PlanAt mid u.plan (Append.nextBudget b)) :
    let out := next mid j u.size
    Changes mid out 0 (j = ·) ∧
    Slot out ⟨j,0⟩ (index (u.size+1)) 0 .int .live (.num (u.size+1 : Nat)) ∧
    Ready out t (u.push (Append.nextItem m x)) ∧ PlanAt out q.plan (Append.nextBudget b) ∧
    Exec p Source.copyInc mid out := by
  have lt : j < m.blocks.size := (Array.getElem?_eq_some_iff.mp f.slot.present).choose
  have slot := f.slot.transport (out := mid) (change.same _ lt f.disjoint) ready.runtime
  have effect : Changes mid (next mid j u.size) 0 (j = ·) :=
    Changes.write slot _ rfl
  have outside : ¬ (u.push (Append.nextItem m x)).touches t j := by
    rw [State.touches_push]
    exact not_or_intro f.disjoint (by simp only [Append.nextItem,Item.owns];omega)
  have name : mid.lookup "d20" = .ok (.loc ⟨j,0⟩) := by
    simp only [Memory.lookup,change.scopes,Memory.enter]
    exact f.cursor
  have bound := Nat.lt_of_lt_of_le (f.more borrow) f.tmp.layout.legal.limit
  refine ⟨effect,slot.after trivial,ready.transport ?_ ready.runtime,?_,increment slot name bound⟩
  · rintro r hit lt
    exact effect.same _ lt (by rintro rfl; exact outside hit)
  · rw [← f.shared]
    exact paid.transport (fun r hit lt => effect.same _ lt (by rintro rfl; exact f.disjoint (.inr hit)))
      ready.runtime

theorem leave (scopes : mid.scopes = m.enter.scopes) :
    To p (.live (.leave :: again :: k) vs mid)
      (.live (test ++ k) vs ⟨mid.blocks,m.scopes⟩) := by
  have empty : mid.actions = [] := by simp only [Memory.actions,scopes,Memory.enter];rfl
  have eq : mid.leave = ⟨mid.blocks,m.scopes⟩ := by simp only [Memory.leave,scopes,Memory.enter];rfl
  refine (To.leave empty).trans ?_
  rw [eq]
  exact To.step (u := .live (.exec .skip :: (test ++ k)) vs ⟨mid.blocks,m.scopes⟩)
    rfl rfl (Exec.skip _ _)

end Theseus.Library.Mini.Copy
