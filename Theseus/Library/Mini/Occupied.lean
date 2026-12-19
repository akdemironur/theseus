import Theseus.Library.Mini.Removal
import Theseus.Library.Mini.Ownership
import Theseus.Library.Mini.PlanOwnership

/-! Each covered block is present below the allocation frontier.
Restoring the vector after mutation requires a complete live prefix
and a separate plan with the same identity as all its elements. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {q : State} {r : Plan} {x : Item} {j : Nat}
  {phase : Phase} {b : Budget}

def Occupied (m : Memory) (j : Nat) := ∃ block, m.blocks[j]? = some (some block)

theorem Occupied.lt (h : Occupied m j) : j < m.blocks.size := by
  obtain ⟨_,hb⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hb).choose

theorem Occupied.live (h : Occupied m j) (dead : m.blocks[j]? = some none) : False := by
  obtain ⟨_,hb⟩ := h
  cases dead.symm.trans hb

theorem PlanLayout.occupied (h : PlanLayout m r) (owned : r.owns j) : Occupied m j := by
  have pos : j = r.root ∨ j = r.allocations.block ∨ j = r.copies.block ∨ j = r.destroyed.block := by
    simp only [Plan.allocations,Plan.copies,Plan.destroyed]
    unfold Plan.owns at owned
    omega
  rcases pos with rfl|rfl|rfl|rfl
  · exact ⟨_,h.direct.present⟩
  · obtain ⟨_,hb⟩ := h.allocations; exact ⟨_,hb⟩
  · obtain ⟨_,hb⟩ := h.copies; exact ⟨_,hb⟩
  · obtain ⟨_,hb⟩ := h.destroyed; exact ⟨_,hb⟩

theorem ItemAt.occupied (h : ItemAt m r x phase) (owned : x.owns j) : Occupied m j := by
  have pos : j = x.root ∨ j = x.payload.block ∨ j = x.plan.block := by
    simp only [Item.payload,Item.plan]
    unfold Item.owns at owned
    omega
  rcases pos with rfl|rfl|rfl
  · exact ⟨_,h.layout.direct.present⟩
  · exact ⟨_,h.payload.present⟩
  · exact ⟨_,h.plan.present⟩

theorem VectorAt.occupied (h : VectorAt m s q phase) (owned : s.owns j) : Occupied m j := by
  have pos : j = s.root ∨ j = s.plan.block ∨ j = s.data.block ∨ j = s.count.block ∨
      j = s.capacity.block := by
    simp only [Site.plan,Site.data,Site.count,Site.capacity]
    unfold Site.owns at owned
    omega
  rcases pos with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,h.layout.direct.present⟩
  · exact ⟨_,h.plan.present⟩
  · exact ⟨_,h.data.present⟩
  · exact ⟨_,h.count.present⟩
  · exact ⟨_,h.capacity.present⟩

theorem Ready.occupied (h : Ready m s q phase) (owned : q.touches s j) : Occupied m j := by
  rcases owned with ((obj|⟨positive,rfl⟩|⟨x,hx,inside⟩)|plan)
  · exact h.vector.occupied obj
  · obtain ⟨_,b,hb,_⟩ := h.layout.table positive
    exact ⟨b,hb⟩
  · exact (h.items x hx).occupied inside
  · exact h.layout.plan.occupied plan

theorem Ready.present (h : Ready m s q phase) (owned : q.touches s j) : j < m.blocks.size :=
  (h.occupied owned).lt

theorem Ready.outside (h : Ready m s q phase) : ¬q.touches s m.blocks.size :=
  fun own => Nat.lt_irrefl _ (h.present own)

theorem Ready.build (v : VectorAt m s q phase) (plan : PlanLayout m q.plan)
    (table : Backing m q.table q.items q.cap) (items : ∀ x ∈ q.items, ItemAt m q.plan x)
    (legal : q.Legal) (external : ∀ j, q.owns s j → ¬q.plan.owns j)
    (distinct : ∀ j, s.owns j → ¬q.dynamic j) :
    Ready m s q phase := by
  refine ⟨⟨v.layout,plan,fun x hx => (items _ hx).layout,?_,?_,legal,external,distinct⟩,v,table,items⟩
  · rcases q with ⟨r,j,xs,cap⟩
    cases table with
    | zero => exact fun _ => rfl
    | live t => exact fun zero => False.elim (Nat.ne_of_gt t.positive zero)
  · rcases q with ⟨r,j,xs,cap⟩
    cases table with
    | zero => exact fun bad => (bad rfl).elim
    | live t => exact fun _ => ⟨plan.direct.runtime,_,t.table.allocated.present,t.table.plain⟩

theorem Ready.reduce (h : Ready m s (q.push x) phase) (v : VectorAt out s q phase)
    (plan : PlanLayout out q.plan) (table : Backing out q.table q.items q.cap)
    (items : ∀ y ∈ q.items, ItemAt out q.plan y) : Ready out s q phase := by
  refine Ready.build v plan table items h.layout.legal.before
    (fun j own => h.layout.external j (State.owns_push.mpr (.inl own))) ?_
  rintro j own (tab|elem)
  · exact h.layout.distinct j own (.inl tab)
  · exact h.layout.distinct j own (.inr (State.inside_push.mpr (.inl elem)))

end Theseus.Library.Mini
