import Theseus.Library.Mini.Context
import Theseus.Library.Mini.PlanCall

/-! A receiver, capacity and tail pointer occupy three consecutive slots.
The binding names come from each caller's entry proof. Releasing this
frame on either exit must preserve all storage outside those slots. -/
namespace Theseus.Library.Mini.ParameterFrame
open Logic Logic.Indexed

def close (m out : Memory) : Memory :=
  ⟨((out.blocks.setIfInBounds (m.blocks.size+2) none).setIfInBounds (m.blocks.size+1) none).setIfInBounds
    m.blocks.size none,m.scopes⟩

structure Returning (names : List (String × Addr)) (m : Memory) (s : Site) (n : Nat) (last : Addr) (out : Memory) : Prop where
  scopes : out.scopes = {names, owned := [m.blocks.size+2,m.blocks.size+1,m.blocks.size]} :: m.scopes
  receiver : out.blocks[m.blocks.size]? = some (some (Method.self cls s.loc))
  capacity : out.blocks[m.blocks.size+1]? = some (some (Method.param .int (.num n)))
  pointer : out.blocks[m.blocks.size+2]? = some (some (Method.param ptrTy (.ptr last)))

variable {names : List (String × Addr)} {m out : Memory} {s : Site} {n j : Nat} {last : Addr}
  {p : Program} {k : Code} {vs : Stack} {ex : ExceptionObject}

@[simp] theorem close_size : (close m out).blocks.size = out.blocks.size := by simp [close]

theorem close_other (free : j < m.blocks.size ∨ m.blocks.size+3 ≤ j) :
    (close m out).blocks[j]? = out.blocks[j]? := by
  simp (disch := omega) [close,Array.getElem?_setIfInBounds_ne]

theorem Returning.dead (h : Returning names m s n last out)
    (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size+3) :
    (close m out).blocks[j]? = some none := by
  have lt := (Array.getElem?_eq_some_iff.mp h.pointer).choose
  rcases show j = m.blocks.size ∨ j = m.blocks.size+1 ∨ j = m.blocks.size+2 by omega with eq|eq|eq
  all_goals
    subst j
    simp only [close,Array.getElem?_setIfInBounds,Array.size_setIfInBounds,ite_true]
    repeat' first | rfl | omega | split

theorem Returning.preserves (h : Returning names m s n last out) {r : Nat}
    (dead : out.blocks[r]? = some none) : (close m out).blocks[r]? = some none := by
  by_cases outside : r < m.blocks.size ∨ m.blocks.size+3 ≤ r
  · exact (close_other outside).trans dead
  · exact h.dead (by omega) (by omega)

theorem Returning.leave (h : Returning names m s n last out) :
    out.actions = [] ∧ out.leave = close m out := by
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  refine ⟨by simp [Memory.actions,h.scopes,empty],?_⟩
  let old : Memory := ⟨out.blocks,m.scopes⟩
  let mid : Memory := ⟨out.blocks.setIfInBounds (m.blocks.size+2) none,m.scopes⟩
  let done : Memory := ⟨mid.blocks.setIfInBounds (m.blocks.size+1) none,m.scopes⟩
  have second : mid.blocks[m.blocks.size+1]? = some (some (Method.param .int (.num n))) := by
    simp (disch := omega) [mid,h.capacity,Array.getElem?_setIfInBounds_ne]
  have first : done.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
    simp (disch := omega) [done,mid,h.receiver,Array.getElem?_setIfInBounds_ne]
  simp only [Memory.leave,h.scopes,List.foldl_cons,List.foldl_nil]
  change Method.release (Method.release (Method.release old (m.blocks.size+2)) (m.blocks.size+1))
    m.blocks.size = _
  rw [Method.release_param (m := old) h.pointer]
  change Method.release (Method.release mid (m.blocks.size+1)) m.blocks.size = _
  rw [Method.release_param (m := mid) second]
  exact Method.release_param (m := done) (t := .ptr ty) (v := .ptr s.loc) first

theorem Returning.normal (h : Returning names m s n last out) :
    To p (.live (.endCall growName .void :: k) vs out) (.live k (.unit :: vs) (close m out)) := by
  obtain ⟨empty,back⟩ := h.leave
  rw [← back]
  exact To.step (u := .live (.leave :: k) (.unit :: vs) out) rfl rfl (To.leave empty)

theorem Returning.unwind (h : Returning names m s n last out) :
    To p (.live (.propagate ex :: .endCall growName .void :: k) vs out)
      (.live (.propagate ex :: k) vs (close m out)) := by
  obtain ⟨empty,back⟩ := h.leave
  rw [← back]
  exact Arguments.propagate rfl empty

variable {t : Site} {b : Budget} {r : Plan} {q : State} {phase : Phase}

theorem close_Ready (h : Ready out t q phase) (rt : m.constantFloor = none)
    (free : ∀ j, m.blocks.size ≤ j → j < m.blocks.size+3 → ¬q.touches t j) :
    Ready (close m out) t q phase := by
  refine h.transport (fun j owned _ => close_other ?_) rt
  by_cases lo : m.blocks.size ≤ j
  · exact .inr (Nat.le_of_not_lt (fun hi => free j lo hi owned))
  · exact .inl (Nat.lt_of_not_le lo)

theorem close_plan (h : PlanAt out r b) (rt : m.constantFloor = none)
    (free : ∀ j, m.blocks.size ≤ j → j < m.blocks.size+3 → ¬r.owns j) :
    PlanAt (close m out) r b := by
  refine h.transport (fun j owned _ => close_other ?_) rt
  by_cases lo : m.blocks.size ≤ j
  · exact .inr (Nat.le_of_not_lt (fun hi => free j lo hi owned))
  · exact .inl (Nat.lt_of_not_le lo)

theorem refusal (h : Ready m s q) (budget : PlanAt m q.plan b)
    {mid : Memory} (ret : Returning names m s n last mid) (sz : mid.blocks.size = m.blocks.size+12)
    (error : mid.blocks[m.blocks.size+11]? = some (some (Dynamic.Rollback.errorBlock 71)))
    (holes : ∀ j, m.blocks.size+3 ≤ j → j < m.blocks.size+11 → mid.blocks[j]? = some none)
    (keep : ∀ j, j < m.blocks.size → mid.blocks[j]? = m.blocks[j]?) :
    let out := close m mid
    out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size+12 ∧
    out.blocks[m.blocks.size+11]? = some (some (Dynamic.Rollback.errorBlock 71)) ∧
    (∀ j, m.blocks.size ≤ j → j < m.blocks.size+11 → out.blocks[j]? = some none) ∧
    (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) ∧
    Ready out s q ∧ PlanAt out q.plan b := by
  intro out
  have old (j : Nat) (lt : j < m.blocks.size) : out.blocks[j]? = m.blocks[j]? :=
    (close_other (.inl lt)).trans (keep j lt)
  refine ⟨rfl,close_size.trans sz,(close_other (.inr (by omega))).trans error,?_,old,
    h.extend old h.runtime,budget.transport (fun _ _ => old _) h.runtime⟩
  intro j lo hi
  rcases Nat.lt_or_ge j (m.blocks.size+3) with lt|ge
  · exact ret.dead lo lt
  · exact ret.preserves (holes _ ge hi)

end Theseus.Library.Mini.ParameterFrame
