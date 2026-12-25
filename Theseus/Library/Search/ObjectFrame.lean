import Theseus.Library.Search.CursorSlots
import Theseus.Library.Search.RawFrame

/-! The two automatic cursor objects and their independent lifetimes. -/
namespace Theseus.Library.Search.Objects
open Logic Logic.Indexed

variable {d : Template} {w : Window d} {n : Names} {m : Memory} {i j count : Nat}
  {p : Program} {δ : Symbols} {k : Code} {vs : Stack}

theorem first (checked : Matches p d δ) (layout : Layout d)
    (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 4 ≤ 2^31) :
    Exec p (Source.init d n .object) (params w n m).enter
      ((left w n m).after d (w.owner.addr w.first)) := by
  let mid := (left w n m).started d
  have nz : m.blocks.size ≠ 0 := by have := inputs.data.bound; omega
  have cur : Inputs w mid := by
    refine inputs.transport ?_ inputs.data.runtime
    intro j lt
    slot_lookup [mid,left,Frame.started,Frame.stage]
  have names : Bound w n mid := fresh.single rfl
  exact Frame.declare (f := left w n m) checked layout nz
    (by change m.blocks.size + 2 ≤ _; omega) rfl (names.first cur _ _)

theorem second (checked : Matches p d δ) (layout : Layout d)
    (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 4 ≤ 2^31) :
    Exec p (Source.finish d n .object) ((left w n m).after d (w.owner.addr w.first))
      (active w n m w.first) := by
  let f := right w n m w.first
  let mid := f.started d
  have sz : f.bs.size = m.blocks.size+2 := by simp [f,right,left,Frame.after]
  have cur : Inputs w mid := by
    refine inputs.transport ?_ inputs.data.runtime
    intro j lt
    slot_lookup [mid,f,right,left,Frame.started,Frame.stage,Frame.after]
  have names : Bound w n mid := fresh.pair rfl
  exact Frame.declare (f := f) checked layout (by omega) (by omega) rfl (names.last cur _ _)

theorem start (checked : Matches p d δ) (layout : Layout d)
    (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 4 ≤ 2^31) :
    To p (.live (entry d n .object k) vs (params w n m).enter)
      (.live (Traversal.code d n .object ++ tail d n .object k) vs (active w n m w.first)) :=
  (first checked layout fresh inputs space _ _).trans
    ((second checked layout fresh inputs space _ _).trans (Segment.one rfl rfl))

end Theseus.Library.Search.Objects
