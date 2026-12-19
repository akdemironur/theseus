import Theseus.Library.Reclaim

/-! Discharge an empty lexical scope or a private receiver after an
arbitrary sequence of reclamations. The enclosing continuation observes
the exact holes left by the body and by the call. -/
namespace Theseus.Library
open Logic Logic.Indexed

variable {m out : Memory} {d : Nat} {W E : Nat → Prop} {cls fn : String} {a : Addr}
  {p : Program} {k : Code} {vs : Stack}

theorem Reclaim.block (h : Reclaim m.enter out d W E) (rt : m.constantFloor = none) :
    To p (.live (.leave :: k) vs out) (.live k vs ⟨out.blocks,m.scopes⟩) ∧
    Reclaim m ⟨out.blocks,m.scopes⟩ d W E := by
  refine ⟨?_,rfl,rt,h.size,h.holes,h.dead,h.freed,h.same⟩
  have close : out.leave = ⟨out.blocks,m.scopes⟩ := by
    simp only [Memory.leave,h.scopes,Memory.enter]
    rfl
  rw [← close]
  apply To.leave
  simp only [Memory.actions,h.scopes,Memory.enter]
  rfl

namespace Method

def restored (m out : Memory) : Memory :=
  ⟨out.blocks.setIfInBounds m.blocks.size none,m.scopes⟩

theorem restored_eq {d : Nat} (h : Reclaim (body cls a .none m) out d W E)
    (outside : ¬W m.blocks.size) :
    out.leave.leave = restored m out := by
  have present : out.blocks[m.blocks.size]? = some (some (self cls a)) := by
    rw [h.same _ (by simp [body,Memory.enter,frame,Arg.attach]) outside]
    simp [body,Memory.enter,frame,Arg.attach]
  have leave : out.leave = ⟨out.blocks,scope .none m.blocks.size :: m.scopes⟩ := by
    simp only [Memory.leave,h.scopes,body,Memory.enter,frame]
    rfl
  rw [leave]
  change release ⟨out.blocks,m.scopes⟩ m.blocks.size = _
  exact release_param (t := .ptr (.record cls)) (v := .ptr a) present

theorem finish_call (h : Reclaim (body cls a .none m) out d W E)
    (outside : ¬W m.blocks.size) (notMain : fn ≠ "main") :
    To p (.live (.leave :: .endCall fn .void :: .barrier :: k) vs out)
      (.live k (.unit :: vs) (restored m out)) := by
  have empty : out.actions = [] := by
    simp only [Memory.actions,h.scopes,body,Memory.enter]
    rfl
  have pending : out.leave.actions = [] := by
    have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,Memory.leave,h.scopes,body,Memory.enter,frame,scope,empty]
  refine (To.leave empty).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs) out.leave) ?_ rfl ?_
  · change [fallthrough fn .void (.barrier :: k) vs out.leave] = _
    simp [fallthrough,notMain]
    rfl
  rw [← restored_eq h outside]
  exact (To.leave pending).trans (Segment.one rfl rfl)

theorem restored_change (h : Reclaim (body cls a .none m) out d W E)
    (rt : m.constantFloor = none) : Reclaim m (restored m out) (d+1) W E := by
  have size : out.blocks.size = m.blocks.size+1+d := by
    simpa only [body,frame,Memory.enter,Arg.attach,Array.size_push] using h.size
  have old (j : Nat) (lt : j < m.blocks.size) :
      (restored m out).blocks[j]? = out.blocks[j]? := by
    simp [restored,Nat.ne_of_gt lt]
  have release : (restored m out).blocks[m.blocks.size]? = some none := by
    simp [restored,show m.blocks.size < out.blocks.size by omega]
  refine ⟨rfl,rt,by simp [restored,size];omega,?_,?_,?_,?_⟩
  · intro j lo hi
    simp only [restored,Array.size_setIfInBounds] at hi
    rcases Nat.eq_or_lt_of_le lo with same|below
    · exact same ▸ release
    · simp only [restored,Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt below)]
      apply h.holes j _ hi
      simpa only [body,frame,Memory.enter,Arg.attach,Array.size_push] using Nat.succ_le_of_lt below
  · intro j dead
    have lt := (Array.getElem?_eq_some_iff.mp dead).choose
    exact (old _ lt).trans (h.dead _ ((prior lt).trans dead))
  · intro j released
    by_cases eq : m.blocks.size = j
    · exact eq ▸ release
    · simp only [restored,Array.getElem?_setIfInBounds_ne eq]
      exact h.freed _ released
  · intro j lt notWritten
    exact (old _ lt).trans ((h.same _ (by simp [body,Memory.enter,frame,Arg.attach];omega)
      notWritten).trans (prior lt))

end Method
end Theseus.Library
