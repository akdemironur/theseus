import Theseus.Library.Unique.Target

/-! The class occupies a root and a scalar member. A nonempty instance
also points at a disjoint allocation. This description is physical.
Exclusive authority to change or delete storage is supplied separately. -/

namespace Theseus.Library.Unique
open Logic.Indexed

def Site.header (s : Site) : Block :=
  { storage := .auto, size := 1, ty := some ty, fill := .uninit, cells := ∅
    localDecl := some s.id, recordBytes := 8, fields := [⟨"d0",false,some s.field,0⟩] }

def Site.block (s : Site) (v : Value) : Block :=
  { storage := .member, size := 1, ty := some (.ptr .int), fill := .uninit
    position := some (s.root,0), cells := (∅ : Std.TreeMap Nat Value).insert 0 v }

def Site.image (s : Site) (q : Point) := s.block (ptr q)

structure Layout (m : Memory) (s : Site) : Prop where
  nz : s.root ≠ 0
  before : s.root < s.member
  header : m.blocks[s.root]? = some (some s.header)
  member : ∃ v, m.blocks[s.member]? = some (some (s.block v))

structure Ready (m : Memory) (s : Site) (q : Point) : Prop where
  layout : Layout m s
  cell : Slot m s.field (s.image q) 0 (.ptr .int) .live (ptr q)
  target : Target m q

variable {m out : Memory} {s : Site} {q r : Point} {j : Nat}

theorem ptr_shape (q : Point) : Shape (.ptr .int) (ptr q) := by cases q <;> trivial
theorem ptr_readable (q : Point) : ptr q ≠ .uninit := by cases q <;> intro e <;> cases e

theorem Layout.bound (l : Layout m s) : s.member < m.blocks.size := by
  obtain ⟨_,h⟩ := l.member
  exact (Array.getElem?_eq_some_iff.mp h).choose

theorem Layout.element (l : Layout m s) : m.element s.loc = .ok s.header := by
  simp [Memory.element,Memory.storageAt,Site.loc,l.nz,l.header,Site.header]

theorem Layout.outside (l : Layout m s) (h : Target m (some j)) : ¬ s.ownsBlock j := by
  obtain ⟨b,a,_⟩ := h
  obtain ⟨v,hv⟩ := l.member
  rintro (rfl|rfl)
  · cases Option.some.inj (Option.some.inj (l.header.symm.trans a.present))
    cases a.storage
  · cases Option.some.inj (Option.some.inj (hv.symm.trans a.present))
    cases a.storage

namespace Ready

theorem of_layout (l : Layout m s) (h : Target m q)
    (slot : ∃ b, Slot m s.field b 0 (.ptr .int) .live (ptr q)) : Ready m s q := by
  obtain ⟨b,hb⟩ := slot
  obtain ⟨v,hv⟩ := l.member
  cases Option.some.inj (Option.some.inj (hb.present.symm.trans hv))
  have stored : v = ptr q := hb.stored
  subst v
  exact ⟨l,hb,h⟩

theorem runtime (h : Ready m s q) : m.constantFloor = none := h.cell.runtime

theorem nz (h : Ready m s q) : m.blocks.size ≠ 0 := by
  have := h.layout.bound
  omega

theorem transport (h : Ready m s q) (rt : out.constantFloor = none)
    (same : ∀ j : Nat, j < m.blocks.size → s.ownsBlock j ∨ q = some j →
      out.blocks[j]? = m.blocks[j]?) : Ready out s q := by
  have lt := h.layout.bound
  have le := h.layout.before
  have field := h.cell.transport (same s.member lt (.inl (.inr rfl))) rt
  refine ⟨⟨h.layout.nz,le,?_,⟨_,field.present⟩⟩,field,?_⟩
  · exact (same _ (by omega) (.inl (.inl rfl))).trans h.layout.header
  · exact h.target.transport (fun _ eq lt => same _ lt (.inr eq))

theorem write (h : Ready m s q) (adopt : Target m r) :
    Ready (put m s.field (s.image q) (ptr r)) s r := by
  have lt := h.layout.before
  have field := h.cell.after (ptr_shape r)
  refine ⟨⟨h.layout.nz,lt,?_,⟨_,field.present⟩⟩,field,adopt.transport ?_⟩
  · simp [put,Site.field,Ne.symm (Nat.ne_of_lt lt),h.layout.header]
  intro j eq _
  subst r
  have ne : s.member ≠ j := fun e => h.layout.outside adopt (.inr e.symm)
  simp [put,Site.field,ne]

end Ready

theorem Layout.separate {d : Site} (a : Layout m s) (b : Layout m d) (ne : s.root ≠ d.root)
    (hs : s.ownsBlock j) (hd : d.ownsBlock j) : False := by
  obtain ⟨x,hx⟩ := a.member
  obtain ⟨y,hy⟩ := b.member
  rcases hs with rfl|rfl <;> rcases hd with eq|eq
  · exact ne eq
  · rw [← eq,a.header] at hy
    have same := congrArg Block.storage (Option.some.inj (Option.some.inj hy))
    cases same
  · rw [eq,b.header] at hx
    have same := congrArg Block.storage (Option.some.inj (Option.some.inj hx))
    cases same
  · rw [eq,hy] at hx
    have same := congrArg Block.position (Option.some.inj (Option.some.inj hx))
    exact ne (congrArg Prod.fst (Option.some.inj same.symm))

end Theseus.Library.Unique
