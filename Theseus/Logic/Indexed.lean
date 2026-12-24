import Theseus.Logic.Heap

/-! Typed scalar locations in the Theseus runtime store. A live
indeterminate cell can be assigned. Only a determinate one can be read.
An allocation ticket names the storage independently of its occupants. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

/-- A shape constraint on stored values. Arithmetic bounds, conversions
and pointer provenance are separate operation-specific obligations. -/
def Shape : Ty → Value → Prop
  | t, .uninit => Memory.scalarElement t = true
  | .ptr _, .ptr _ | .uchar, .num _ | .int, .num _ | .uint, .num _ | .bool, .num _
  | .long, .num _ | .ulong, .num _ | .float32, .fp .binary32 _
  | .float64, .fp .binary64 _ => True
  | _, _ => False

structure Slot (m : Memory) (a : Addr) (b : Block) (g : Nat) (t : Ty)
    (phase : Phase) (v : Value) : Prop where
  nz : a.block ≠ 0
  present : m.blocks[a.block]? = some (some b)
  bound : a.index < b.size
  ty : b.ty = some t
  gen : b.generation = g
  state : Memory.cellPhase b a.index = phase
  stored : b.cells.getD a.index b.fill = v
  shape : Shape t v
  runtime : m.constantFloor = none

structure Allocation (m : Memory) (j : Nat) (b : Block) (kind : Storage)
    (t : Ty) (size : Nat) : Prop where
  nz : j ≠ 0
  present : m.blocks[j]? = some (some b)
  storage : b.storage = kind
  ty : b.ty = some t
  extent : b.size = size

inductive Valid (m : Memory) : Key → Entry → Prop where
  | element : Slot m a b g t ph v → Valid m (cellKey a) (.cell g t ph v)
  | allocation : Allocation m j b kind t size → Valid m (ownerKey j) (.owner kind t size)

def heap (γ : GName) (m : Memory) := inventory γ (Valid m)
def cell (γ : GName) (a : Addr) (g : Nat) (t : Ty) (ph : Phase) (v : Value) :=
  ticket γ (cellKey a) (.cell g t ph v)
def owner (γ : GName) (j : Nat) (kind : Storage) (t : Ty) (size : Nat) :=
  ticket γ (ownerKey j) (.owner kind t size)

abbrev integer (γ : GName) (a : Addr) (g : Nat) (n : Int) :=
  cell γ a g .int .live (.num n)

variable {γ : GName} {m out : Memory} {a d : Addr} {b c : Block}
  {t t' : Ty} {ph ph' : Phase} {v w : Value} {g g' j size : Nat} {kind : Storage}

theorem of_scalar : world γ m ⊢ heap γ m := by
  apply inventory.map
  rintro _ _ ⟨x,y,n,h,rfl,rfl⟩
  exact Valid.element (b := y) (a := x)
    ⟨h.nz,h.present,by rw [h.idx,h.size]; decide,h.ty,rfl,
      by simp [Memory.cellPhase,h.scalar,h.live],by rw [h.idx,h.cells],trivial,h.runtime⟩

theorem of_point {n : Int} : point γ a g n ⊢ integer γ a g n := by
  unfold point integer cell intEntry
  iintro ⟨-,X⟩
  iexact X

theorem exclusive :
    cell γ a g t ph v ∗ cell γ a g' t' ph' w ⊢ False := ticket.exclusive

theorem owner_exclusive {k : Storage} {n : Nat} :
    owner γ j kind t size ∗ owner γ j k t' n ⊢ False := ticket.exclusive

theorem agreement :
    heap γ m ∗ cell γ a g t ph v ⊢ ⌜∃ b, Slot m a b g t ph v⌝ := by
  refine (inventory.lookup (P := Valid m) (k := cellKey a) (e := .cell g t ph v)).trans ?_
  iintro %ok
  ipureintro
  cases a
  cases ok with
  | @element d b _ _ _ _ h => exact ⟨b,h⟩

theorem owner_agreement :
    heap γ m ∗ owner γ j kind t size ⊢ ⌜∃ b, Allocation m j b kind t size⌝ := by
  refine (inventory.lookup (P := Valid m) (k := ownerKey j) (e := .owner kind t size)).trans ?_
  iintro %ok
  ipureintro
  cases ok with
  | allocation h => exact ⟨_,h⟩

theorem stale (dead : m.blocks[a.block]? = some none) :
    heap γ m ∗ cell γ a g t ph v ⊢ False := by
  refine agreement.trans ?_
  iintro %bad
  obtain ⟨_,h⟩ := bad
  have := h.present
  simp [dead] at this

theorem wrong_generation (present : m.blocks[a.block]? = some (some b)) (ne : b.generation ≠ g) :
    heap γ m ∗ cell γ a g t ph v ⊢ False := by
  refine agreement.trans ?_
  iintro %bad
  obtain ⟨_,h⟩ := bad
  cases Option.some.inj (Option.some.inj (h.present.symm.trans present))
  exact (ne h.gen).elim

namespace Slot

theorem element (s : Slot m a b g t ph v) : m.element a = .ok b := by
  simp [Memory.element, Memory.storageAt, s.nz, s.present, s.bound]

theorem load (s : Slot m a b g t .live v) (readable : v ≠ .uninit) :
    m.load (.loc a) = .ok v := by
  simp [Memory.load, s.element, Memory.accessFault, s.state, s.stored]

theorem uninitialized (s : Slot m a b g t .live .uninit) :
    m.load (.loc a) = .error (.ub "read of indeterminate value") := by
  simp [Memory.load, s.element, Memory.accessFault, s.state, s.stored]

theorem inactive (s : Slot m a b g t ph v) (notLive : ph ≠ .live) (w : Value) :
    (∃ f, m.load (.loc a) = .error f) ∧ (∃ f, m.write (.loc a) w = .error f) := by
  cases h : b.scalarPrefix <;>
    simp [Memory.load,Memory.write,s.element,Memory.accessFault,s.state,notLive,h]

theorem modifiable (s : Slot m a b g t .live v) : m.modifiable (.loc a) = .ok () := by
  simp [Memory.modifiable,s.runtime]; rfl

theorem transport (s : Slot m a b g t ph v) (same : out.blocks[a.block]? = m.blocks[a.block]?)
    (runtime : out.constantFloor = none) : Slot out a b g t ph v :=
  { s with present := same.trans s.present, runtime }

end Slot

def put (m : Memory) (a : Addr) (b : Block) (v : Value) : Memory :=
  { m with blocks := m.blocks.setIfInBounds a.block (some {b with cells := b.cells.insert a.index v}) }

theorem Slot.write (h : Slot m a b g t .live v) (w : Value) :
    m.write (.loc a) w = .ok (put m a b w) := by
  simp [Memory.write,h.element,Memory.accessFault,h.state,put]

theorem Slot.after (h : Slot m a b g t .live v) (typed : Shape t w) :
    Slot (put m a b w) a {b with cells := b.cells.insert a.index w} g t .live w := by
  have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
  exact ⟨h.nz,by simp [put,lt],h.bound,h.ty,h.gen,h.state,by simp,typed,h.runtime⟩

/-- Framing needs inequality of addresses, including two different
indices within the very same block. -/
theorem Slot.frame (h : Slot m a b g t .live v) (other : Slot m d c g' t' ph' w)
    (ne : a ≠ d) (new : Value) : ∃ c', Slot (put m a b new) d c' g' t' ph' w := by
  by_cases same : a.block = d.block
  · have diff : a.index ≠ d.index := fun eq => ne (by cases a; cases d; simp_all)
    have eq := other.present
    rw [← same,h.present] at eq
    cases Option.some.inj (Option.some.inj eq)
    have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
    refine ⟨{b with cells := b.cells.insert a.index new},other.nz,by simp [put,← same,lt],
      other.bound,other.ty,other.gen,other.state,?_,other.shape,other.runtime⟩
    simp [Std.TreeMap.getD_insert,diff,other.stored]
  · exact ⟨c,other.transport (by simp [put,same]) h.runtime⟩

theorem Slot.preserves (h : Slot m a b g t .live v) (new : Value) :
    ExceptKey (cellKey a) (Valid m) (Valid (put m a b new)) := by
  intro k e diff ok
  cases ok with
  | element s =>
    obtain ⟨_,pres⟩ := h.frame s (fun eq => diff (congrArg cellKey eq)) new
    exact .element pres
  | @allocation j c kind t size s =>
    by_cases same : a.block = j
    · subst j
      cases Option.some.inj (Option.some.inj (h.present.symm.trans s.present))
      have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
      exact .allocation (b := {b with cells := b.cells.insert a.index new})
        ⟨s.nz,by simp [put,lt],s.storage,s.ty,s.extent⟩
    · exact .allocation (b := c) {s with present := by simp [put,same,s.present]}

theorem write (h : Slot m a b g t .live v) (typed : Shape t w) :
    heap γ m ∗ cell γ a g t .live v ⊢
      |==> (heap γ (put m a b w) ∗ cell γ a g t .live w) :=
  inventory.update (h.preserves w) (.element (h.after typed))

theorem write_frame (h : Slot m a b g t .live v) (typed : Shape t w) (R : Assertion) :
    heap γ m ∗ cell γ a g t .live v ∗ R ⊢
      |==> (heap γ (put m a b w) ∗ cell γ a g t .live w ∗ R) := by
  iintro ⟨W,X,F⟩
  imod write h typed $$ [$W $X] with ⟨W,X⟩
  imodintro
  iframe

end Theseus.Logic.Indexed
