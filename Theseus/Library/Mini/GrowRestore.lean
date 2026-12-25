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

theorem immediate (h : m.constantFloor = none) :
    Returning m s n last (frame m s n last) :=
  returning h rfl (fun _ _ _ => rfl)

end Theseus.Library.Mini.Grow
