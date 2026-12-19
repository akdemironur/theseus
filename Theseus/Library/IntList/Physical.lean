import Theseus.Logic.GuardLocal
import Theseus.Logic.StableRules
import Theseus.Library.IntList.Reach
import Theseus.Library.Method

/-! The active receiver is valid during an ordinary call and during
destruction. A member read uses its slot, independently of other nodes. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {p : Program} {m out : Memory} {s : Site} {a b : Addr} {phase : Phase}
  {n : Node} {xs : List Node} {arg : Method.Arg} {e : Expr}

def Guarded (m : Memory) := m.blocks[0]? = some none

theorem Guarded.nz (h : Guarded m) : m.blocks.size ≠ 0 :=
  Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp h).choose

structure Active (m : Memory) (s : Site) (phase : Phase) : Prop where
  alive : phase = .live ∨ phase = .destroying
  element : m.element s.loc = .ok (s.header phase)

theorem Layout.active (l : Layout m s xs phase) (ok : phase = .live ∨ phase = .destroying) :
    Active m s phase :=
  ⟨ok,by simp [Memory.element,Memory.storageAt,Site.loc,l.nz,l.header,Site.header]⟩

namespace Active

theorem address (l : Active m s phase) : m.address (.loc s.loc) = .ok (.ptr s.loc) := by
  simp [Memory.address,l.element,Site.header,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem recordAt (l : Active m s phase) :
    m.recordAt s.loc = .ok (s.loc,s.header phase) := by
  simp only [Memory.recordAt,l.element]
  rcases l.alive with rfl|rfl <;> rfl

theorem receiver (l : Active m s phase) : m.receiver (.ptr s.loc) = .ok (s.loc,s.header phase) := by
  simp [Memory.receiver,Memory.deref,l.element,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact l.recordAt

theorem mostDerived (l : Active m s phase) : m.mostDerived (.ptr s.loc) = .ok (.loc s.loc) := by
  simp [Memory.mostDerived,l.receiver,Site.header,l.element,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem recordName (l : Active m s phase) : m.recordName (.ptr s.loc) = .ok cls := by
  simp [Memory.recordName,l.receiver,Site.header,ty,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem checkCall (l : Active m s phase) : m.checkCall (.loc s.loc) = .ok () := by
  simp only [Memory.checkCall,Memory.receiver,l.recordAt,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rcases l.alive with rfl|rfl <;> rfl

theorem designate (l : Active m s phase) : m.designate (.ptr s.loc) = .ok (.loc s.loc) := by
  simp only [Memory.designate,Memory.deref,l.element,Bind.bind,Except.bind]
  rcases l.alive with rfl|rfl <;> rfl

theorem member (l : Active m s phase) : m.member (.loc s.loc) "d4" = .ok (.loc s.field) := by
  simp only [Memory.member,l.recordAt]
  rfl

end Active

structure Inside (m : Memory) (s : Site) (a : Addr) (phase := Phase.live) : Prop where
  active : Active m s phase
  head : Slot m s.field (s.member (.ptr a)) 0 ptrTy .live (.ptr a)
  receiver : ∃ d, m.lookup "this" = .ok (.loc d) ∧ m.load (.loc d) = .ok (.ptr s.loc)

abbrev localMem (s : Site) (arg : Method.Arg) (m : Memory) := Method.body cls s.loc arg m

theorem Guarded.frame (g : Guarded m) : Guarded (localMem s arg m) :=
  (Method.prior (Nat.pos_of_ne_zero g.nz)).trans g

theorem Ready.inside (h : Ready m s xs phase) (active : phase = .live ∨ phase = .destroying)
    (distinct : arg.distinct) : Inside (localMem s arg m) s (top xs) phase := by
  have next : Ready (localMem s arg m) s xs phase :=
    h.transport (fun j mem => Method.prior (h.layout.owned mem)) (Method.runtime h.runtime)
  exact ⟨next.layout.active active,next.field,Method.receiver distinct (by have := h.layout.bound; omega)⟩

theorem NodeAt.designate (h : NodeAt m n b) : m.designate (.ptr n.loc) = .ok (.loc n.loc) := by
  simp only [Memory.designate,Memory.deref,h.element,Bind.bind,Except.bind]
  rfl

end Theseus.Library.IntList
