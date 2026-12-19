import Theseus.Library.Mini.GrowExit

namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

variable {m out : Memory} {s t : Site} {n j : Nat} {last : Addr} {b : Budget} {r : Plan}
  {q : State} {phase : Phase}

theorem frame_dead (dead : m.blocks[j]? = some none) :
    (frame m s n last).blocks[j]? = some none :=
  (prior (Array.getElem?_eq_some_iff.mp dead).choose).trans dead

theorem close_kept (lt : j < m.blocks.size)
    (keep : out.blocks[j]? = (frame m s n last).blocks[j]?) :
    (close m out).blocks[j]? = m.blocks[j]? :=
  (close_other (.inl lt)).trans (keep.trans (prior lt))

theorem close_dead (h : Returning m s n last out) (dead : out.blocks[j]? = some none) :
    (close m out).blocks[j]? = some none := h.preserves dead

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

theorem immediate (h : m.constantFloor = none) :
    Returning m s n last (frame m s n last) :=
  returning h rfl (fun _ _ _ => rfl)

end Theseus.Library.Mini.Grow
