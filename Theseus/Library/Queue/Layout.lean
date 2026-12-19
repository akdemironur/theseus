import Theseus.Library.Queue.Public
import Theseus.Library.QueueModel
import Theseus.Logic.Indexed

/-! The physical layout of a freshly constructed automatic queue. The
structural part records no values of scalar fields. It may be combined
with indexed field permissions to recover the precise singleton blocks. -/

namespace Theseus.Library.Queue
open Circular Logic.Indexed

inductive Field where
  | data | capacity | head | count
  deriving DecidableEq

namespace Field

def id : Field → String
  | .data => "d2" | .capacity => "d3" | .head => "d4" | .count => "d5"

def offset : Field → Nat
  | .data => 0 | .capacity => 8 | .head => 12 | .count => 16

def number : Field → Nat
  | .data => 1 | .capacity => 2 | .head => 3 | .count => 4

def ty : Field → Ty
  | .data => .ptr .int | _ => .int

def addr (f : Field) (s : Site) : Addr := ⟨s.root + f.number,0⟩

def binding (f : Field) (s : Site) : Member := ⟨f.id,false,some (f.addr s),f.offset⟩

def value (f : Field) (s : Site) (q : Buffer Int) : Value :=
  match f with
  | .data => .ptr s.base
  | .capacity => .num q.capacity
  | .head => .num q.head
  | .count => .num q.count

def block (f : Field) (s : Site) (v : Value) : Block :=
  { storage := .member, size := 1, ty := some f.ty, fill := .uninit
    position := some (s.root,f.offset)
    cells := (∅ : Std.TreeMap Nat Value).insert 0 v }

def image (f : Field) (s : Site) (q : Buffer Int) : Block := f.block s (f.value s q)

theorem address (f : Field) (s : Site) :
    s.root < (f.addr s).block ∧ (f.addr s).block ≤ s.root + 4 := by
  cases f <;> simp [addr,number]

theorem apart {f g : Field} (s : Site) (ne : f ≠ g) :
    (f.addr s).block ≠ (g.addr s).block := by
  cases f <;> cases g <;> simp_all [addr,number]

theorem typed (f : Field) (s : Site) (q : Buffer Int) : Shape f.ty (f.value s q) := by
  cases f <;> trivial

theorem replace (f : Field) (s : Site) (v w : Value) :
    {f.block s v with cells := (f.block s v).cells.insert 0 w} = f.block s w := rfl

end Field

def Site.header (s : Site) : Block :=
  { storage := .auto, size := 1, ty := some ty, fill := .uninit, cells := ∅
    localDecl := some s.id, recordBytes := 24
    fields := [Field.data.binding s, Field.capacity.binding s,
               Field.head.binding s, Field.count.binding s] }

/-- An output parameter can precede the queue or follow its members.
It may share storage with the buffer, subject to the caller's separation
of the output cell from the borrowed subrange. -/
def Site.outside (s : Site) (a : Addr) := a.block < s.root ∨ s.root + 4 < a.block

structure Layout (m : Memory) (s : Site) : Prop where
  borrowed : s.base.block < s.root
  header : m.blocks[s.root]? = some (some s.header)
  members : ∀ f : Field, ∃ v, m.blocks[(f.addr s).block]? = some (some (f.block s v))

structure Ready (m : Memory) (s : Site) (q : Buffer Int) : Prop where
  layout : Layout m s
  fields : ∀ f : Field, Slot m (f.addr s) (f.image s q) 0 f.ty .live (f.value s q)

variable {m m' : Memory} {s : Site} {q r : Buffer Int}

theorem Layout.bound (l : Layout m s) : s.root + 4 < m.blocks.size := by
  obtain ⟨_,h⟩ := l.members .count
  exact (Array.getElem?_eq_some_iff.mp h).choose

theorem Layout.nz (l : Layout m s) : s.root ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt l.borrowed)

theorem Layout.element (l : Layout m s) : m.element s.loc = .ok s.header := by
  simp [Memory.element,Memory.storageAt,Site.loc,l.nz,l.header,Site.header]

namespace Ready

theorem of_layout (l : Layout m s)
    (slots : ∀ f : Field, ∃ b, Slot m (f.addr s) b 0 f.ty .live (f.value s q)) : Ready m s q := by
  refine ⟨l,fun f => ?_⟩
  obtain ⟨b,h⟩ := slots f
  obtain ⟨v,hv⟩ := l.members f
  cases Option.some.inj (Option.some.inj (h.present.symm.trans hv))
  have stored : v = f.value s q := h.stored
  subst v
  exact h

theorem runtime (h : Ready m s q) : m.constantFloor = none := (h.fields .data).runtime

theorem transport (h : Ready m s q) (same : ∀ j, s.root ≤ j → j ≤ s.root + 4 →
    m'.blocks[j]? = m.blocks[j]?) (runtime : m'.constantFloor = none) : Ready m' s q := by
  have fields : ∀ f : Field, Slot m' (f.addr s) (f.image s q) 0 f.ty .live (f.value s q) :=
    fun f => (h.fields f).transport
      (same _ (Nat.le_of_lt (f.address s).1) (f.address s).2) runtime
  exact ⟨⟨h.layout.borrowed, (same _ (by rfl) (by omega)).trans h.layout.header,
    fun f => ⟨_,(fields f).present⟩⟩,fields⟩

theorem frame (h : Ready m s q) {a : Addr} (outside : s.outside a) (b : Block) (v : Value) :
    Ready (put m a b v) s q := by
  refine h.transport (m' := put m a b v) ?_ h.runtime
  intro j lo hi
  have ne : a.block ≠ j := by unfold Site.outside at outside; omega
  simp [put,ne]

theorem write (h : Ready m s q) (f : Field)
    (others : ∀ g : Field, g ≠ f → g.value s q = g.value s r) :
    Ready (put m (f.addr s) (f.image s q) (f.value s r)) s r := by
  let out := put m (f.addr s) (f.image s q) (f.value s r)
  have fields : ∀ g : Field, Slot out (g.addr s) (g.image s r) 0 g.ty .live (g.value s r) := by
    intro g
    by_cases e : g = f
    · subst g
      exact (h.fields f).after (f.typed s r)
    · unfold Field.image
      rw [← others _ e]
      exact (h.fields g).transport (by simp [out,put,Field.apart s (Ne.symm e)]) h.runtime
  have same : out.blocks[s.root]? = m.blocks[s.root]? := by
    simp [out,put,(Ne.symm (Nat.ne_of_lt (f.address s).1))]
  exact ⟨⟨h.layout.borrowed,same.trans h.layout.header,fun g => ⟨_,(fields g).present⟩⟩,fields⟩

end Ready
end Theseus.Library.Queue
