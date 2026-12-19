import Theseus.Logic.Changes

/-! Non-owning positions in a scalar array. The identity includes the
lifetime generation, which a bare C++ address does not encode. A position
can be compared or advanced without granting a permission to read. -/
namespace Theseus.Logic.Iter

structure Owner where
  block : Nat
  generation : Nat
  ty : Ty
  size : Nat

def Owner.addr (o : Owner) (i : Nat) : Addr := ⟨o.block,i⟩

structure Live (m : Memory) (o : Owner) : Prop where
  nz : o.block ≠ 0
  positive : 0 < o.size
  storage : ∃ b, m.blocks[o.block]? = some (some b) ∧ b.generation = o.generation ∧
    b.ty = some o.ty ∧ b.size = o.size ∧ b.phase = .live ∧ b.position = none ∧
    b.elements = none ∧ b.scalarPrefix = none
  runtime : m.constantFloor = none

structure Position where
  owner : Owner
  index : Nat

def Position.addr (p : Position) := p.owner.addr p.index
def Position.next (p : Position) : Position := ⟨p.owner,p.index+1⟩

structure Valid (m : Memory) (p : Position) : Prop where
  live : Live m p.owner
  bound : p.index ≤ p.owner.size

structure Span (m : Memory) (first last : Position) : Prop where
  same : first.owner = last.owner
  ordered : first.index ≤ last.index
  lastValid : Valid m last

variable {m out : Memory} {o : Owner} {p q : Position} {i j n : Nat} {b : Block} {W : Nat → Prop}

theorem Live.bound (h : Live m o) : o.block < m.blocks.size :=
  (Array.getElem?_eq_some_iff.mp h.storage.choose_spec.1).choose

theorem Live.valid (h : Live m o) (le : i ≤ o.size) : Valid m ⟨o,i⟩ := ⟨h,le⟩

theorem Live.span (h : Live m o) (ord : i ≤ j) (le : j ≤ o.size) :
    Span m ⟨o,i⟩ ⟨o,j⟩ := ⟨rfl,ord,h.valid le⟩

theorem Span.firstValid (h : Span m p q) : Valid m p :=
  ⟨h.same.symm ▸ h.lastValid.live, h.same.symm ▸ Nat.le_trans h.ordered h.lastValid.bound⟩

theorem Span.empty (h : Span m p q) : p.index = q.index ↔ p = q := by
  constructor
  · have := h.same
    cases p; cases q
    simp_all
  · rintro rfl; rfl

theorem Span.advance (h : Span m p q) (more : p.index < q.index) :
    Span m p.next q := ⟨h.same,more,h.lastValid⟩

theorem Span.cannot_advance_end : ¬Span m p.next p :=
  fun h => (Nat.lt_irrefl p.index) h.ordered

theorem Span.incompatible (foreign : p.owner ≠ q.owner) :
    ¬Span m p q := fun h => foreign h.same

theorem Span.backwards (gt : q.index < p.index) :
    ¬Span m p q := fun h => Nat.not_le_of_gt gt h.ordered

theorem Live.preserve (h : Live m o) (writes : Indexed.Changes m out n W) : Live out o := by
  obtain ⟨b,atBlock,props⟩ := h.storage
  obtain ⟨_,after⟩ := writes.shape _ b atBlock
  exact ⟨h.nz,h.positive,⟨_,after,props⟩,writes.runtime h.runtime⟩

theorem Live.transport (h : Live m o) (same : out.blocks[o.block]? = m.blocks[o.block]?)
    (rt : out.constantFloor = none) : Live out o := by
  obtain ⟨b,atBlock,props⟩ := h.storage
  exact ⟨h.nz,h.positive,⟨b,same.trans atBlock,props⟩,rt⟩

theorem Valid.preserve (h : Valid m p) (writes : Indexed.Changes m out n W) :
    Valid out p := ⟨h.live.preserve writes,h.bound⟩

theorem Span.preserve (h : Span m p q) (writes : Indexed.Changes m out n W) :
    Span out p q := ⟨h.same,h.ordered,h.lastValid.preserve writes⟩

theorem Live.retired (gone : m.blocks[o.block]? = some none) : ¬Live m o := by
  intro live
  obtain ⟨_,here,_⟩ := live.storage
  simp [gone] at here

theorem Live.replaced (now : m.blocks[o.block]? = some (some b))
    (different : b.generation ≠ o.generation) : ¬Live m o := by
  intro live
  obtain ⟨_,here,gen,_⟩ := live.storage
  cases Option.some.inj (Option.some.inj (here.symm.trans now))
  exact different gen

theorem Live.ended (now : m.blocks[o.block]? = some (some b))
    (dead : b.phase ≠ .live) : ¬Live m o := by
  intro live
  obtain ⟨_,here,_,_,_,phase,_⟩ := live.storage
  cases Option.some.inj (Option.some.inj (here.symm.trans now))
  exact dead phase

/-- Even a saved one-past position cannot be used after reallocation. -/
theorem Span.stale (gone : m.blocks[p.owner.block]? = some none) : ¬Span m p q :=
  fun h => Live.retired gone h.firstValid.live

theorem Live.extent (h : Live m o) : Memory.CompleteExtent m o.block o.block o.size := by
  obtain ⟨b,here,_,_,size,_,root,_⟩ := h.storage
  rw [← size]
  exact .direct here root (size.symm ▸ h.positive)

theorem Live.offset (h : Live m o) (le : i+j ≤ o.size) :
    m.offset (.ptr (o.addr i)) j = .ok (.ptr (o.addr (i+j))) := by
  obtain ⟨b,here,_,_,size,_⟩ := h.storage
  have nz : (o.addr i == Addr.null) = false := by
    change (o.block == 0 && i == 0) = false
    simp [h.nz]
  unfold Owner.addr at nz
  simp [Memory.offset,nz,Memory.storageAt,Owner.addr,h.nz,here,size,
    show ¬(i : Int)+j > o.size by omega,show ¬(i : Int)+j < 0 by omega,Bind.bind,Except.bind]
  rfl

theorem Live.designate (h : Live m o) (lt : i < o.size) :
    m.designate (.ptr (o.addr i)) = .ok (.loc (o.addr i)) := by
  obtain ⟨b,here,_,_,size,live,_,elements,_⟩ := h.storage
  have el : m.element (o.addr i) = .ok b := by
    simp [Memory.element,Memory.storageAt,Owner.addr,h.nz,here,size,lt]
  simp [Memory.designate,Memory.deref,el,live,elements,show (Phase.live == .constructing) = false by rfl,
    show (Phase.live == .ended) = false by rfl,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Live.distance (h : Live m o) (_le : i ≤ o.size) :
    m.diff (.ptr (o.addr i)) (.ptr (o.addr 0)) = .ok i := by
  obtain ⟨b,here,_,_,size,_⟩ := h.storage
  have nz : (o.addr 0 == Addr.null) = false := by
    change (o.block == 0 && 0 == 0) = false
    simp [h.nz]
  unfold Owner.addr at nz
  simp [Memory.diff,nz,Memory.storageAt,Owner.addr,h.nz,here,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Live.end_not_readable (h : Live m o) :
    m.load (.loc (o.addr o.size)) = .error (.ub "out-of-bounds access") := by
  obtain ⟨b,here,_,_,size,_⟩ := h.storage
  simp [Memory.load,Memory.element,Memory.storageAt,Owner.addr,h.nz,here,size]

end Theseus.Logic.Iter
