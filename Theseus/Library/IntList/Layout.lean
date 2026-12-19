import Theseus.Library.IntList.Model
import Theseus.Logic.Indexed

/-! Physical layouts keep the current contents of scalar fields abstract.
The stronger predicates connect the recursive list to actual machine loads. -/
namespace Theseus.Library.IntList
open Logic.Indexed

def memberBlock (root offset : Nat) (t : Ty) (v : Value) : Block :=
  { storage := .member, size := 1, ty := some t, fill := .uninit
    position := some (root,offset), cells := (∅ : Std.TreeMap Nat Value).insert 0 v }

def Site.header (s : Site) (phase : Phase) : Block :=
  { storage := .auto, size := 1, ty := some ty, fill := .uninit, cells := ∅,
    localDecl := some s.id, phase, recordBytes := 8, fields := [⟨"d4",false,some s.field,0⟩] }

def Site.member (s : Site) (v : Value) := memberBlock s.root 0 ptrTy v

def Node.header (a : Node) : Block :=
  { storage := .dynamic false, size := 1, ty := some nodeTy, fill := .uninit, cells := ∅,
    recordBytes := 16, destructor := some "",
    fields := [⟨"d2",false,some a.data,0⟩,⟨"d3",false,some a.next,8⟩] }

def Node.payload (a : Node) (v : Value) := memberBlock a.root 0 .int v
def Node.link (a : Node) (v : Value) := memberBlock a.root 8 ptrTy v

structure NodeLayout (m : Memory) (a : Node) : Prop where
  nz : a.root ≠ 0
  header : m.blocks[a.root]? = some (some a.header)
  data : ∃ v, m.blocks[a.data.block]? = some (some (a.payload v))
  next : ∃ v, m.blocks[a.next.block]? = some (some (a.link v))

structure NodeAt (m : Memory) (a : Node) (tail : Addr) : Prop where
  nz : a.root ≠ 0
  header : m.blocks[a.root]? = some (some a.header)
  data : Slot m a.data (a.payload (.num a.value)) 0 .int .live (.num a.value)
  next : Slot m a.next (a.link (.ptr tail)) 0 ptrTy .live (.ptr tail)

inductive Chain (m : Memory) : List Node → Prop
  | nil : Chain m []
  | cons : NodeAt m a (top xs) → Chain m xs → Chain m (a :: xs)

structure Layout (m : Memory) (s : Site) (xs : List Node) (phase := Phase.live) : Prop where
  nz : s.root ≠ 0
  header : m.blocks[s.root]? = some (some (s.header phase))
  field : ∃ v, m.blocks[s.field.block]? = some (some (s.member v))
  nodes : ∀ a ∈ xs, NodeLayout m a

structure Ready (m : Memory) (s : Site) (xs : List Node) (phase := Phase.live) : Prop where
  nz : s.root ≠ 0
  header : m.blocks[s.root]? = some (some (s.header phase))
  field : Slot m s.field (s.member (.ptr (top xs))) 0 ptrTy .live (.ptr (top xs))
  chain : Chain m xs
  sep : separated xs
  distinct : ∀ j, s.owns j → ¬inside xs j

variable {m out : Memory} {s : Site} {a : Node} {tail : Addr} {xs ys : List Node}
  {phase : Phase} {j : Nat}

theorem NodeAt.layout (h : NodeAt m a tail) : NodeLayout m a :=
  ⟨h.nz,h.header,⟨_,h.data.present⟩,⟨_,h.next.present⟩⟩

theorem NodeLayout.bound (h : NodeLayout m a) : a.root + 2 < m.blocks.size := by
  obtain ⟨_,hb⟩ := h.next
  exact (Array.getElem?_eq_some_iff.mp hb).choose

theorem Chain.layout (h : Chain m xs) (b : Node) (hb : b ∈ xs) : NodeLayout m b := by
  induction h with
  | nil => contradiction
  | cons node _ ih =>
    cases hb with
    | head => exact node.layout
    | tail _ mem => exact ih mem

theorem Ready.layout (h : Ready m s xs phase) : Layout m s xs phase :=
  ⟨h.nz,h.header,⟨_,h.field.present⟩,h.chain.layout⟩

theorem Layout.bound (h : Layout m s xs phase) : s.root + 1 < m.blocks.size := by
  obtain ⟨_,hb⟩ := h.field
  exact (Array.getElem?_eq_some_iff.mp hb).choose

theorem Layout.owned (h : Layout m s xs phase) (mem : footprint s xs j) :
    j < m.blocks.size := by
  rcases mem with root | ⟨a,ha,member⟩
  · exact Nat.lt_of_le_of_lt root.2 h.bound
  · exact Nat.lt_of_le_of_lt member.2 (h.nodes a ha).bound

theorem NodeLayout.transport (h : NodeLayout m a)
    (keep : ∀ j, a.owns j → out.blocks[j]? = m.blocks[j]?) : NodeLayout out a := by
  obtain ⟨x,hx⟩ := h.data
  obtain ⟨y,hy⟩ := h.next
  refine ⟨h.nz,(keep _ ?_).trans h.header,⟨x,(keep _ ?_).trans hx⟩,⟨y,(keep _ ?_).trans hy⟩⟩ <;>
    simp [Node.owns,Node.data,Node.next]

theorem Layout.transport (h : Layout m s xs phase)
    (keep : ∀ j, footprint s xs j → out.blocks[j]? = m.blocks[j]?) : Layout out s xs phase := by
  obtain ⟨x,hx⟩ := h.field
  refine ⟨h.nz,(keep _ (.inl ?_)).trans h.header,⟨x,(keep _ (.inl ?_)).trans hx⟩,?_⟩
  · simp [Site.owns]
  · simp [Site.owns,Site.field]
  · intro a ha
    exact (h.nodes a ha).transport (fun j hj => keep j (.inr ⟨a,ha,hj⟩))

theorem NodeAt.transport (h : NodeAt m a tail)
    (keep : ∀ j, a.owns j → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : NodeAt out a tail := by
  refine ⟨h.nz,(keep _ ?_).trans h.header,
    h.data.transport (keep _ ?_) rt,h.next.transport (keep _ ?_) rt⟩ <;>
    simp [Node.owns,Node.data,Node.next]

theorem Chain.transport (h : Chain m xs)
    (keep : ∀ j, inside xs j → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Chain out xs := by
  induction h with
  | nil => exact .nil
  | cons node _ ih =>
    exact .cons (node.transport (fun j hj => keep j (inside_cons.mpr (.inl hj))) rt)
      (ih (fun j hj => keep j (inside_cons.mpr (.inr hj))))

theorem Ready.runtime (h : Ready m s xs phase) : m.constantFloor = none := h.field.runtime

theorem Ready.transport (h : Ready m s xs phase)
    (keep : ∀ j, footprint s xs j → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Ready out s xs phase := by
  refine ⟨h.nz,(keep _ (.inl ?_)).trans h.header,h.field.transport (keep _ (.inl ?_)) rt,
    h.chain.transport (fun j hj => keep j (.inr hj)) rt,h.sep,h.distinct⟩ <;>
    simp [Site.owns,Site.field]

end Theseus.Library.IntList
