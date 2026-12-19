import Theseus.Library.Mini.GrowthCharge

/-! Both constructor exits retire the private capacity parameter and
receiver after the hook. Neither the returned allocation nor the active
exception is owned by the constructor frame. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed

def close (g : Growth) (m : Memory) : Memory :=
  ⟨(m.blocks.setIfInBounds g.arg.block none).setIfInBounds g.self.block none,
    g.f.named :: g.f.rest⟩

structure Returning (g : Growth) (m : Memory) : Prop where
  scopes : m.scopes = g.inside.scopes
  receiver : m.blocks[g.self.block]? = some (some (Method.self cls g.f.site.loc))
  capacity : m.blocks[g.arg.block]? = some (some (Method.param .int (.num g.cap)))

variable {g : Growth} {m : Memory} {k : Code} {vs : Stack} {p : Program}
  {i : Info} {j : Nat}

@[simp] theorem close_size (g : Growth) (m : Memory) :
    (g.close m).blocks.size = m.blocks.size := by simp [close]

theorem close_prior (lt : j < g.f.bs.size+5) :
    (g.close m).blocks[j]? = m.blocks[j]? := by
  simp [close,arg,self,show g.f.bs.size+5 ≠ j by omega,show g.f.bs.size+6 ≠ j by omega]

theorem close_last : (g.close m).blocks[g.table]? = m.blocks[g.table]? := by
  simp [close,arg,self,table]

namespace Returning

theorem leave (h : g.Returning m) :
    m.actions = [] ∧ m.leave.actions = [] ∧ m.leave.leave = g.close m := by
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  have exit : m.leave = ⟨m.blocks,g.scope :: g.f.named :: g.f.rest⟩ := by
    simp only [Memory.leave,h.scopes,inside,Memory.enter]
    rfl
  refine ⟨by simp only [Memory.actions,h.scopes,inside,Memory.enter]; rfl,?_,?_⟩
  · simp [exit,Memory.actions,scope,empty]
  rw [exit]
  let mid := Memory.mk m.blocks (g.f.named :: g.f.rest)
  change Method.release (Method.release mid g.arg.block) g.self.block = _
  rw [Method.release_param (m := mid) h.capacity]
  refine Method.release_param (t := .ptr ty) (v := .ptr g.f.site.loc) ?_
  change (m.blocks.setIfInBounds g.arg.block none)[g.self.block]? = _
  rw [Array.getElem?_setIfInBounds_ne (by simp [arg,self])]
  exact h.receiver

theorem normal (h : g.Returning m) :
    To p (.live (.leave :: g.endCtor i k) vs m)
      (.live (g.f.next i k) vs (g.close m)) := by
  obtain ⟨empty,pending,back⟩ := h.leave
  refine (To.leave empty).trans ?_
  refine To.step (u := .live (.leave :: .drop :: g.f.next i k) (.unit :: vs) m.leave) rfl rfl ?_
  rw [← back]
  exact (To.leave pending).trans (Segment.one rfl rfl)

theorem unwind (h : g.Returning m) :
    To p (.live (.propagate g.ex :: g.tail i k) vs m)
      (.live (.destroyMembers (.loc g.f.site.loc) :: .propagate g.ex ::
        .initLocal i g.f.binding g.f.site.loc :: k) vs (g.close m)) := by
  obtain ⟨empty,pending,back⟩ := h.leave
  rw [← back]
  exact (Arguments.propagate (rest := g.endCtor i k) rfl empty).trans
    ((Arguments.propagate (rest := .drop :: g.f.next i k) rfl pending).trans (Segment.one rfl rfl))

end Returning
end Theseus.Library.Mini.Growth
