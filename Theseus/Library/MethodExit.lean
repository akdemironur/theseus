import Theseus.Library.ReclaimFrame
import Theseus.Library.Dynamic.Storage

/-! Receiver cleanup for a call with one by-reference parameter. The
reference does not own its target. Both normal and exceptional returns
retire the receiver even if the body extends the store. -/
namespace Theseus.Library.Method
open Logic Logic.Indexed

structure Returning (m out : Memory) (cls : String) (a : Addr) (arg : Arg) : Prop where
  scopes : out.scopes = (body cls a arg m).scopes
  count : arg.cost = 1
  receiver : out.blocks[m.blocks.size]? = some (some (self cls a))

namespace Returning

variable {m out : Memory} {cls fn : String} {a : Addr} {arg : Arg}
  {p : Program} {k : Code} {vs : Stack} {W : Nat → Prop} {d : Nat} {ex : ExceptionObject}

theorem close (h : Returning m out cls a arg) :
    out.actions = [] ∧ out.leave.actions = [] ∧ out.leave.leave = restored m out := by
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  have leave : out.leave = ⟨out.blocks,scope arg m.blocks.size :: m.scopes⟩ := by
    simp only [Memory.leave,h.scopes,body,Memory.enter,frame]
    rfl
  refine ⟨by simp only [Memory.actions,h.scopes,body,Memory.enter]; rfl,?_,?_⟩
  · simp [leave,Memory.actions,scope,empty]
  rw [leave]
  have owned : arg.owned m.blocks.size = [] := by
    have one := h.count
    cases arg <;> first | rfl | cases one
  simp only [Memory.leave,scope,owned,List.nil_append,List.foldl_cons,List.foldl_nil]
  exact release_param (m := ⟨out.blocks,m.scopes⟩) (t := .ptr (.record cls)) (v := .ptr a) h.receiver

theorem normal (h : Returning m out cls a arg) (notMain : fn ≠ "main") :
    To p (.live (.leave :: .endCall fn .void :: k) vs out)
      (.live k (.unit :: vs) (restored m out)) := by
  obtain ⟨empty,pending,back⟩ := h.close
  refine (To.leave empty).trans ?_
  refine To.step (u := .live (.leave :: k) (.unit :: vs) out.leave) ?_ rfl ?_
  · change [fallthrough fn .void k vs out.leave] = _
    simp [fallthrough,notMain]
    rfl
  rw [← back]
  exact To.leave pending

theorem unwind {rest : Code} (h : Returning m out cls a arg)
    (next : nextUnwind ex rest = .cleanup [.leave] (.endCall fn .void :: k)) :
    To p (.live (.propagate ex :: rest) vs out)
      (.live (.propagate ex :: k) vs (restored m out)) := by
  obtain ⟨empty,pending,back⟩ := h.close
  rw [← back]
  exact (Arguments.propagate (rest := .endCall fn .void :: k) next empty).trans
    (Arguments.propagate rfl pending)

theorem install (h : Returning m out cls a arg) (b : Block) :
    Returning m (Dynamic.install out b) cls a arg ∧
    restored m (Dynamic.install out b) = Dynamic.install (restored m out) b := by
  have lt := (Array.getElem?_eq_some_iff.mp h.receiver).choose
  refine ⟨⟨h.scopes,h.count,by simp [Dynamic.install,Array.getElem?_push,Nat.ne_of_lt lt,h.receiver]⟩,?_⟩
  simp [Dynamic.install,restored,Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt]

theorem changed (c : Changes (body cls a arg m) out d W) (cost : arg.cost = 1)
    (outside : ¬W m.blocks.size) :
    Returning m out cls a arg ∧ Changes m (restored m out) (d+1) W := by
  have sz : (body cls a arg m).blocks.size = m.blocks.size + 1 := by
    cases arg <;> cases cost <;> simp [body,frame,Memory.enter,Arg.attach]
  have size := c.size
  rw [sz] at size
  have old (j : Nat) (lt : j < m.blocks.size) :
      (restored m out).blocks[j]? = out.blocks[j]? := by
    simp [restored,Nat.ne_of_gt lt]
  refine ⟨⟨c.scopes,cost,?_⟩,rfl,by simp [restored,size];omega,?_,?_,?_,?_⟩
  · rw [c.same _ (by rw [sz];omega) outside]
    cases arg <;> cases cost <;> simp [body,Memory.enter,frame,Arg.attach]
  · intro j lo hi
    simp only [restored,Array.size_setIfInBounds] at hi
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · subst j; simp [restored,show m.blocks.size < out.blocks.size by omega]
    · simp only [restored,Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt lt)]
      exact c.retired j (by rw [sz];omega) hi
  · intro j dead
    have lt := (Array.getElem?_eq_some_iff.mp dead).choose
    exact (old _ lt).trans (c.dead _ ((prior lt).trans dead))
  · intro j b present
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    rw [old _ lt]
    exact c.shape _ b ((prior lt).trans present)
  · intro j lt nw
    exact (old _ lt).trans ((c.same _ (by rw [sz];omega) nw).trans (prior lt))

end Returning
end Theseus.Library.Method
