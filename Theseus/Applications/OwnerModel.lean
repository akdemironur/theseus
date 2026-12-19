import Theseus.Framework.FieldSteps
import Theseus.Library.Unique.Library
import Theseus.Library.Unique.Spec
import Theseus.Library.Unique.Publish

namespace Theseus.Applications.Owner
open Logic Logic.Indexed Library Library.Unique

def update (m : Memory) (s : Site) (q r : Point) :=
  put m s.field (s.image q) (ptr r)

def transferred (m : Memory) (s d : Site) (q r : Point) :=
  update (Framework.dropped (update m d r none) q) s q r

def field := (cpp_select% (Framework.layout library cls)).record.fields.head!.id

theorem addressValue (q : Point) : ptr q = .ptr (Framework.baseAddress q) := by
  cases q <;> rfl

variable {m out : Memory} {s d : Site} {q r : Point} {j : Nat}

theorem validTarget (h : Target m q) : Framework.Disposable m false .int 1 q := by
  rintro j rfl
  exact h

theorem receiver (l : Layout m s) (rt : m.constantFloor = none) :
    Method.Direct m s.loc s.header cls :=
  ⟨l.nz,l.header,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩

def SlotAt (m : Memory) (s : Site) (q : Point) :=
  Framework.MemberSlot m s.loc s.field cls field s.header (s.image q) 0 (.ptr .int)
    (.ptr (Framework.baseAddress q))

theorem pointer (h : Ready m s q) : SlotAt m s q := by
  exact ⟨receiver h.layout h.runtime,⟨_,rfl,rfl⟩,addressValue q ▸ h.cell⟩

theorem outside (h : Ready m s q) (j : Nat) (own : s.ownsBlock j) : q ≠ some j := by
  rintro rfl
  exact h.layout.outside h.target own

theorem stale (h : Ready m s q) : SlotAt (Framework.dropped m q) s q := by
  apply Framework.MemberSlot.transport (pointer h)
  · intro j _ own
    exact Framework.dropped_other m (outside h _ own)
  · exact Framework.dropped_runtime h.runtime _

theorem frame (l : Layout m s) (same : ∀ j, s.ownsBlock j → out.blocks[j]? = m.blocks[j]?) :
    Layout out s := by
  obtain ⟨v,hv⟩ := l.member
  exact ⟨l.nz,l.before,(same _ (.inl rfl)).trans l.header,v,(same _ (.inr rfl)).trans hv⟩

noncomputable def representation : View where
  live := Layout
  hold := handle
  address := by
    intro m s h
    simp [Memory.address,h.element,Site.header,Bind.bind,Except.bind,Pure.pure,Except.pure]
  bound := fun l => ⟨l.bound,l.before⟩
  present := by
    intro m s j l own
    rcases own with rfl|rfl
    · exact ⟨_,l.header⟩
    · obtain ⟨_,h⟩ := l.member
      exact ⟨_,h⟩
  active := fun l => ⟨_,l.header,rfl⟩
  distinct := handle.exclusive
  frame := frame
  outside := Layout.outside
  separate := Layout.separate

end Theseus.Applications.Owner
