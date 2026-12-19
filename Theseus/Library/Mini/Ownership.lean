import Theseus.Library.Mini.TableOwnership
import Theseus.Library.Mini.VectorOwnership
import Theseus.Library.Mini.TrackedOwnership

/-! A vector owns its automatic container, live pointer table (if any)
and a separating conjunction of its live prefix. The plan is shared
by identity. Its mutable counters are framed independently. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Ready (m : Memory) (s : Site) (q : State) (phase := Phase.live) : Prop where
  layout : Layout m s q phase
  vector : VectorAt m s q phase
  table : Backing m q.table q.items q.cap
  items : ∀ x ∈ q.items, ItemAt m q.plan x

def itemsBatch (r : Plan) (xs : List Item) := xs.flatMap (itemBatch r)

def resources (s : Site) (q : State) :=
  vectorBatch s q ++ (tableBatch q ++ itemsBatch q.plan q.items)

def representation (γ : GName) (s : Site) (q : State) := tickets γ (resources s q)

variable {m out : Memory} {s : Site} {q next : State} {r : Plan} {x : Item}
  {phase : Phase} {xs : List Item} {k : Key} {e : Entry} {γ : GName}

theorem Ready.runtime (h : Ready m s q phase) : m.constantFloor = none := h.layout.runtime

theorem Ready.transport (h : Ready m s q phase)
    (keep : ∀ j, q.owns s j ∨ q.plan.owns j → Kept m out j)
    (rt : out.constantFloor = none) : Ready out s q phase := by
  refine ⟨h.layout.transport keep rt,h.vector.transport (fun j hj => keep j (.inl (.inl hj))) rt,?_,?_⟩
  · have kept : ∀ j, q.cap ≠ 0 → q.table = j → Kept m out j :=
      fun _ nz eq => keep _ (.inl (.inr (.inl ⟨nz,eq⟩)))
    have table := h.table
    rcases q with ⟨r,j,xs,cap⟩
    cases table with
    | zero => exact .zero
    | live t =>
      exact Backing.transport (.live t)
        (kept _ (Nat.ne_of_gt t.positive) rfl
          (Array.getElem?_eq_some_iff.mp t.table.allocated.present).choose) rt
  · intro x hx
    exact (h.items x hx).transport
      (fun j hj => keep j (.inl (.inr (.inr ⟨x,hx,hj⟩)))) rt

theorem Ready.extend (h : Ready m s q phase) (keep : ∀ j, Kept m out j)
    (rt : out.constantFloor = none) : Ready out s q phase :=
  h.transport (fun j _ => keep j) rt

theorem Ready.prefix (h : Ready m s q phase) {i : Nat} (lt : i < q.cap) :
    (slots q.items q.cap)[i]? ≠ some .null ↔ i < q.size :=
  slots_nonnull (fun x hx => (h.items x hx).layout.direct.nz) lt

theorem itemsBatch.member (mem : k ∈ (itemsBatch r xs).map Prod.fst) : inside xs k.1 := by
  obtain ⟨⟨k,e⟩,found,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,hx,hk⟩ := List.mem_flatMap.mp found
  exact ⟨x,hx,itemBatch.member (List.mem_map.mpr ⟨(_, _),hk,rfl⟩)⟩

theorem itemsBatch.unique (sep : separated xs) : ((itemsBatch r xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    rw [itemsBatch,List.flatMap_cons,List.map_append,List.nodup_append]
    refine ⟨itemBatch.unique _ _,ih tail,?_⟩
    rintro a ha b hb rfl
    obtain ⟨y,mem,owns⟩ := itemsBatch.member hb
    exact head y mem _ (itemBatch.member ha) owns

theorem itemsBatch.covers (h : ∀ x ∈ xs, ItemAt m r x) :
    Covers m (itemsBatch r xs) (inside xs) := by
  rintro k e ok ⟨x,hx,owns⟩
  obtain ⟨pair,hp,rfl⟩ := List.mem_map.mp (itemBatch.covers (h _ hx) k e ok owns)
  exact List.mem_map.mpr ⟨pair,List.mem_flatMap.mpr ⟨x,hx,hp⟩,rfl⟩

theorem resources.member (mem : k ∈ (resources s q).map Prod.fst) : q.owns s k.1 := by
  simp only [resources,List.map_append,List.mem_append] at mem
  exact mem.imp vectorBatch.member (Or.imp tableBatch.member itemsBatch.member)

theorem resources.unique (l : Layout m s q phase) : ((resources s q).map Prod.fst).Nodup := by
  simp only [resources,List.map_append,List.nodup_append]
  refine ⟨vectorBatch.unique _ _,⟨tableBatch.unique _,itemsBatch.unique l.legal.separate,?_⟩,?_⟩
  · rintro a ha b hb rfl
    have eq := (tableBatch.member ha).2
    exact l.legal.distinct (eq.symm ▸ itemsBatch.member hb)
  · rintro a ha b hb rfl
    exact l.distinct _ (vectorBatch.member ha)
      ((List.mem_append.mp hb).imp tableBatch.member itemsBatch.member)

theorem resources.covers (h : Ready m s q phase) : Covers m (resources s q) (q.owns s) :=
  (vectorBatch.covers h.layout.vector).append
    ((tableBatch.covers h.table).append (itemsBatch.covers h.items))

theorem resources.valid (h : Ready m s q phase) (mem : (k,e) ∈ resources s q) : Valid m k e := by
  simp only [resources,List.mem_append] at mem
  rcases mem with left|table|items
  · exact vectorBatch.valid h.vector left
  · exact tableBatch.valid h.table table
  · obtain ⟨x,hx,hk⟩ := List.mem_flatMap.mp items
    exact itemBatch.valid (h.items _ hx) hk

theorem representation.split (legal : q.Legal) :
    representation γ s q ⊣⊢ tickets γ (vectorBatch s q) ∗ storage γ q.table q.items q.cap ∗
      tickets γ (itemsBatch q.plan q.items) := by
  unfold representation resources
  constructor
  · iintro H
    ihave ⟨V,H⟩ := (tickets.append _ _).1 $$ H
    ihave ⟨T,X⟩ := (tickets.append _ _).1 $$ H
    ihave T := (tableBatch.iff legal).1 $$ T
    iframe
  · iintro ⟨V,T,X⟩
    ihave T := (tableBatch.iff legal).2 $$ T
    ihave H := (tickets.append _ _).2 $$ [$T $X]
    iapply (tickets.append _ _).2 $$ [$V $H]

theorem representation.read (l : Layout m s q phase) :
    heap γ m ∗ representation γ s q ⊢ ⌜Ready m s q phase⌝ := by
  unfold heap representation
  refine tickets.valid.trans ?_
  iintro %ok
  ipureintro
  simp only [resources,List.mem_append] at ok
  refine ⟨l,vectorBatch.read l.vector (fun _ _ h => ok _ _ (.inl h)),
    tableBatch.read l (fun _ _ h => ok _ _ (.inr (.inl h))),?_⟩
  intro x hx
  have valid : ∀ k e, (k,e) ∈ itemBatch q.plan x → Valid m k e :=
    fun k e hit => ok k e (.inr (.inr (List.mem_flatMap.mpr ⟨x,hx,hit⟩)))
  have it := l.items x hx
  exact ⟨it,it.payload.slot (valid _ _ (by simp [itemBatch,Item.payload])),
    it.plan.slot (valid _ _ (by simp [itemBatch,Item.plan]))⟩

theorem representation.exchange (h : Ready m s q phase) (post : Ready out s next phase)
    (source : ∀ j, next.dynamic j → q.dynamic j ∨ m.blocks.size ≤ j)
    (keep : ∀ j, j < m.blocks.size → ¬q.owns s j → out.blocks[j]? = m.blocks[j]?) :
    heap γ m ∗ representation γ s q ⊢ |==> (heap γ out ∗ representation γ s next) :=
  heap.exchange (resources.covers h) (resources.unique post.layout)
    (fun _ _ mem => resources.valid post mem)
    (fun _ mem => (resources.member mem).elim (fun u => .inl (.inl u))
      (fun u => (source _ u).imp_left Or.inr)) keep post.runtime

end Theseus.Library.Mini
