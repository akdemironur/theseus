import Theseus.Library.Mini.GrowCall

/-! A body may allocate, transfer ownership and unwind before it leaves
the three arguments behind. Retiring those arguments preserves both
the earlier blocks and every block appended by the body. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def close (m out : Memory) : Memory :=
  ⟨((out.blocks.setIfInBounds (m.blocks.size+2) none).setIfInBounds (m.blocks.size+1) none).setIfInBounds
    m.blocks.size none,m.scopes⟩

structure Returning (m : Memory) (s : Site) (n : Nat) (last : Addr) (out : Memory) : Prop where
  scopes : out.scopes = (frame m s n last).scopes
  receiver : out.blocks[m.blocks.size]? = some (some (Method.self cls s.loc))
  capacity : out.blocks[m.blocks.size+1]? = some (some (Method.param .int (.num n)))
  pointer : out.blocks[m.blocks.size+2]? = some (some (Method.param ptrTy (.ptr last)))

variable {m out : Memory} {s : Site} {n j : Nat} {last : Addr}
  {p : Program} {k : Code} {vs : Stack} {ex : ExceptionObject}

@[simp] theorem close_size : (close m out).blocks.size = out.blocks.size := by simp [close]

theorem close_other (free : j < m.blocks.size ∨ m.blocks.size+3 ≤ j) :
    (close m out).blocks[j]? = out.blocks[j]? := by
  simp (disch := omega) [close,Array.getElem?_setIfInBounds_ne]

theorem Returning.dead (h : Returning m s n last out)
    (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size+3) :
    (close m out).blocks[j]? = some none := by
  have lt := (Array.getElem?_eq_some_iff.mp h.pointer).choose
  rcases show j = m.blocks.size ∨ j = m.blocks.size+1 ∨ j = m.blocks.size+2 by omega with eq|eq|eq
  all_goals
    subst j
    simp only [close,Array.getElem?_setIfInBounds,Array.size_setIfInBounds,ite_true]
    repeat' first | rfl | omega | split

theorem Returning.preserves (h : Returning m s n last out) {r : Nat}
    (dead : out.blocks[r]? = some none) : (close m out).blocks[r]? = some none := by
  by_cases outside : r < m.blocks.size ∨ m.blocks.size+3 ≤ r
  · exact (close_other outside).trans dead
  · exact h.dead (by omega) (by omega)

theorem Returning.leave (h : Returning m s n last out) :
    out.actions = [] ∧ out.leave = close m out := by
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  refine ⟨by simp [Memory.actions,h.scopes,frame,scope,empty],?_⟩
  let old : Memory := ⟨out.blocks,m.scopes⟩
  let mid : Memory := ⟨out.blocks.setIfInBounds (m.blocks.size+2) none,m.scopes⟩
  let done : Memory := ⟨mid.blocks.setIfInBounds (m.blocks.size+1) none,m.scopes⟩
  have second : mid.blocks[m.blocks.size+1]? = some (some (Method.param .int (.num n))) := by
    simp (disch := omega) [mid,h.capacity,Array.getElem?_setIfInBounds_ne]
  have first : done.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
    simp (disch := omega) [done,mid,h.receiver,Array.getElem?_setIfInBounds_ne]
  simp only [Memory.leave,h.scopes,frame,scope,List.foldl_cons,List.foldl_nil]
  change Method.release (Method.release (Method.release old (m.blocks.size+2)) (m.blocks.size+1))
    m.blocks.size = _
  rw [Method.release_param (m := old) h.pointer]
  change Method.release (Method.release mid (m.blocks.size+1)) m.blocks.size = _
  rw [Method.release_param (m := mid) second]
  exact Method.release_param (m := done) (t := .ptr ty) (v := .ptr s.loc) first

theorem Returning.normal (h : Returning m s n last out) :
    To p (.live (.endCall growName .void :: k) vs out) (.live k (.unit :: vs) (close m out)) := by
  obtain ⟨empty,back⟩ := h.leave
  rw [← back]
  exact To.step (u := .live (.leave :: k) (.unit :: vs) out) rfl rfl (To.leave empty)

theorem Returning.unwind (h : Returning m s n last out) :
    To p (.live (.propagate ex :: .endCall growName .void :: k) vs out)
      (.live (.propagate ex :: k) vs (close m out)) := by
  obtain ⟨empty,back⟩ := h.leave
  rw [← back]
  exact Arguments.propagate rfl empty

theorem returning (rt : m.constantFloor = none)
    (scopes : out.scopes = (frame m s n last).scopes)
    (keep : ∀ j, m.blocks.size ≤ j → j < m.blocks.size+3 →
      out.blocks[j]? = (frame m s n last).blocks[j]?) : Returning m s n last out :=
  ⟨scopes,(keep _ (by omega) (by omega)).trans self,
    (keep _ (by omega) (by omega)).trans (capacity rt).present,
    (keep _ (by omega) (by omega)).trans (pointer rt).present⟩

end Theseus.Library.Mini.Grow
