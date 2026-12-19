import Theseus.Library.Direct
import Theseus.Library.OneField
import Theseus.Library.Mini.Site
import Theseus.Library.Dynamic.Rules

/-! Layout is independent of current scalar and pointer values. The shared
plan is a live object outside the vector footprint. Each allocated item
has a separate dynamic root, two members and a destructor. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic

def Plan.allocations (q : Plan) : Addr := ⟨q.root+1,0⟩
def Plan.copies (q : Plan) : Addr := ⟨q.root+2,0⟩
def Plan.destroyed (q : Plan) : Addr := ⟨q.root+3,0⟩
def Plan.header (q : Plan) (phase := Phase.live) : Block :=
  {storage := .auto, size := 1, ty := some planTy, fill := .uninit, cells := ∅
   localDecl := some q.id, phase, recordBytes := 12
   fields := [⟨"d0",false,some q.allocations,0⟩,⟨"d1",false,some q.copies,4⟩,
     ⟨"d2",false,some q.destroyed,8⟩]}

def Site.plan (s : Site) : Addr := ⟨s.root+1,0⟩
def Site.data (s : Site) : Addr := ⟨s.root+2,0⟩
def Site.count (s : Site) : Addr := ⟨s.root+3,0⟩
def Site.capacity (s : Site) : Addr := ⟨s.root+4,0⟩
def Site.header (s : Site) (phase := Phase.live) : Block :=
  {storage := .auto, size := 1, ty := some ty, fill := .uninit, cells := ∅
   localDecl := some s.id, phase, recordBytes := 24
   fields := [⟨"d12",false,some s.plan,0⟩,⟨"d13",false,some s.data,8⟩,
     ⟨"d14",false,some s.count,16⟩,⟨"d15",false,some s.capacity,20⟩]}

def Item.payload (x : Item) : Addr := ⟨x.root+1,0⟩
def Item.plan (x : Item) : Addr := ⟨x.root+2,0⟩
def Item.header (x : Item) (phase := Phase.live) : Block :=
  {storage := .dynamic false, size := 1, ty := some trackedTy, fill := .uninit, cells := ∅
   phase, recordBytes := 16, destructor := some trackedDtorName
   fields := [⟨"d5",false,some x.payload,0⟩,⟨"d6",false,some x.plan,8⟩]}

def Field (m : Memory) (j root offset : Nat) (t : Ty) :=
  ∃ v, m.blocks[j]? = some (some (OneField.member root offset t v))

structure PlanLayout (m : Memory) (q : Plan) : Prop where
  direct : Method.Direct m q.loc (q.header .live) planCls
  allocations : Field m q.allocations.block q.root 0 .int
  copies : Field m q.copies.block q.root 4 .int
  destroyed : Field m q.destroyed.block q.root 8 .int

structure VectorLayout (m : Memory) (s : Site) (phase := Phase.live) : Prop where
  direct : Method.Direct m s.loc (s.header phase) cls
  plan : Field m s.plan.block s.root 0 (.ptr planTy)
  data : Field m s.data.block s.root 8 tableTy
  count : Field m s.count.block s.root 16 .int
  capacity : Field m s.capacity.block s.root 20 .int

structure ItemLayout (m : Memory) (x : Item) (phase := Phase.live) : Prop where
  direct : Method.Direct m x.loc (x.header phase) trackedCls
  payload : Field m x.payload.block x.root 0 .int
  plan : Field m x.plan.block x.root 8 (.ptr planTy)

structure Layout (m : Memory) (s : Site) (q : State) (phase := Phase.live) : Prop where
  vector : VectorLayout m s phase
  plan : PlanLayout m q.plan
  items : ∀ x ∈ q.items, ItemLayout m x
  zero : q.cap = 0 → q.table = 0
  table : q.cap ≠ 0 → Simple m q.table
  legal : q.Legal
  external : ∀ j, q.owns s j → ¬ q.plan.owns j
  distinct : ∀ j, s.owns j → ¬ q.dynamic j

variable {m out : Memory} {s : Site} {q : State} {r : Plan} {x : Item} {phase : Phase}
  {a : Addr} {b : Block} {name : String} {j root offset : Nat} {t : Ty}

theorem slot_at {v : Value} (ok : Valid m (cellKey a) (.cell 0 t .live v)) :
    ∃ b, Slot m a b 0 t .live v := by
  cases a
  cases ok with
  | @element _ b _ _ _ _ slot => exact ⟨b,slot⟩

theorem Field.slot {v : Value} (h : Field m j root offset t)
    (ok : Valid m (cellKey ⟨j,0⟩) (.cell 0 t .live v)) :
    Slot m ⟨j,0⟩ (OneField.member root offset t v) 0 t .live v := by
  obtain ⟨b,slot⟩ := slot_at ok
  obtain ⟨w,hw⟩ := h
  cases Option.some.inj (Option.some.inj (slot.present.symm.trans hw))
  have eq : w = v := slot.stored
  subst w
  exact slot

def Kept (m out : Memory) (j : Nat) : Prop :=
  j < m.blocks.size → out.blocks[j]? = m.blocks[j]?

theorem Field.keep (h : Field m j root offset t) (same : Kept m out j) :
    Field out j root offset t := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v,(same (Array.getElem?_eq_some_iff.mp hv).choose).trans hv⟩

theorem kept_direct (h : Method.Direct m a b name) (same : Kept m out a.block)
    (rt : out.constantFloor = none) : Method.Direct out a b name :=
  h.transport (same (Array.getElem?_eq_some_iff.mp h.present).choose) rt

theorem PlanLayout.transport (l : PlanLayout m r) (keep : ∀ j, r.owns j → Kept m out j)
    (rt : out.constantFloor = none) : PlanLayout out r := by
  refine ⟨kept_direct l.direct (keep _ ?_) rt,l.allocations.keep (keep _ ?_),
    l.copies.keep (keep _ ?_),l.destroyed.keep (keep _ ?_)⟩ <;>
    simp [Plan.owns,Plan.loc,Plan.allocations,Plan.copies,Plan.destroyed]

theorem VectorLayout.transport (l : VectorLayout m s phase) (keep : ∀ j, s.owns j → Kept m out j)
    (rt : out.constantFloor = none) : VectorLayout out s phase := by
  refine ⟨kept_direct l.direct (keep _ ?_) rt,l.plan.keep (keep _ ?_),l.data.keep (keep _ ?_),
    l.count.keep (keep _ ?_),l.capacity.keep (keep _ ?_)⟩ <;>
    simp [Site.owns,Site.loc,Site.plan,Site.data,Site.count,Site.capacity]

theorem ItemLayout.transport (l : ItemLayout m x phase) (keep : ∀ j, x.owns j → Kept m out j)
    (rt : out.constantFloor = none) : ItemLayout out x phase := by
  refine ⟨kept_direct l.direct (keep _ ?_) rt,l.payload.keep (keep _ ?_),l.plan.keep (keep _ ?_)⟩ <;>
    simp [Item.owns,Item.loc,Item.payload,Item.plan]

theorem Layout.transport (l : Layout m s q phase)
    (keep : ∀ j, q.owns s j ∨ q.plan.owns j → Kept m out j)
    (rt : out.constantFloor = none) : Layout out s q phase := by
  refine ⟨l.vector.transport (fun j h => keep j (.inl (.inl h))) rt,
    l.plan.transport (fun j h => keep j (.inr h)) rt,?_,l.zero,?_,l.legal,l.external,l.distinct⟩
  · intro x mem
    exact (l.items x mem).transport
      (fun j h => keep j (.inl (.inr (.inr ⟨x,mem,h⟩)))) rt
  · intro nonempty
    obtain ⟨_,b,hb,plain⟩ := l.table nonempty
    exact ⟨rt,b,(keep _ (.inl (.inr (.inl ⟨nonempty,rfl⟩)))
      (Array.getElem?_eq_some_iff.mp hb).choose).trans hb,plain⟩

theorem Layout.runtime (l : Layout m s q phase) : m.constantFloor = none := l.vector.direct.runtime

theorem Layout.extend (l : Layout m s q phase) (keep : ∀ j, Kept m out j)
    (rt : out.constantFloor = none) : Layout out s q phase :=
  l.transport (fun j _ => keep j) rt

end Theseus.Library.Mini
