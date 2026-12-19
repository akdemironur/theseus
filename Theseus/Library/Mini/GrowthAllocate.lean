import Theseus.Library.Mini.GrowthExit
import Theseus.Logic.Assignment

/-! After a successful charge the new-expression initializes every
pointer slot to null. The actual assignment evaluates its left operand
in the enlarged heap. It updates only the data member. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic

def Site.bindTable (s : Site) (m : Memory) (q : State) (j : Nat) :=
  put m s.data (OneField.member s.root 8 tableTy (.ptr q.ptr)) (.ptr ⟨j,0⟩)

theorem VectorAt.bindTable {s : Site} {m : Memory} {q : State} {phase : Phase}
    (h : VectorAt m s q phase) (j : Nat) :
    VectorAt (s.bindTable m q j) s {q with table := j} phase := by
  have rt := h.data.runtime
  have root := h.layout.direct.transport (out := s.bindTable m q j)
    (by simp [Site.bindTable,put,Site.loc,Site.data]) rt
  have plan := h.plan.transport (out := s.bindTable m q j)
    (by simp [Site.bindTable,put,Site.plan,Site.data]) rt
  have data := h.data.after (w := .ptr ⟨j,0⟩) trivial
  have count := h.count.transport (out := s.bindTable m q j)
    (by simp [Site.bindTable,put,Site.count,Site.data]) rt
  have cap := h.capacity.transport (out := s.bindTable m q j)
    (by simp [Site.bindTable,put,Site.capacity,Site.data]) rt
  exact ⟨⟨root,⟨_,plan.present⟩,⟨_,data.present⟩,⟨_,count.present⟩,⟨_,cap.present⟩⟩,
    plan,data,count,cap⟩

namespace Growth
variable {g : Growth} {b : Budget} {j : Nat} {p : Program}

def allocated (g : Growth) (b : Budget) :=
  install (g.charged b) (PointerArray.empty trackedTy g.cap)
def stored (g : Growth) (b : Budget) := g.f.site.bindTable (g.allocated b) g.initial g.table

theorem paid_size (h : PlanAt g.f.before g.r b) : (g.charged b).blocks.size = g.table := by
  rw [(paid h).2.size,inside_size]
  rfl

theorem apart (h : PlanAt g.f.before g.r b) (lo : g.f.bs.size ≤ j) : ¬g.r.owns j :=
  fun own => Nat.not_lt_of_ge lo (h.layout.bound own)

theorem paid_prior (h : PlanAt g.f.before g.r b)
    (lo : g.f.bs.size ≤ j) (hi : j < g.f.bs.size+7) :
    (g.charged b).blocks[j]? = g.inside.blocks[j]? :=
  (paid h).2.same j (by rw [inside_size]; exact hi) (apart h lo)

theorem new_slots (h : PlanAt g.f.before g.r b) (room : g.f.bs.size+9 ≤ 2^31)
    (legal : g.cap ≤ limit) :
    Eval p Source.newSlots (g.charged b) (.ptr g.state.ptr) (g.allocated b) := by
  have live := (paid h).1
  have change := (paid h).2
  have name : (g.charged b).lookup "d11" = .ok (.loc g.arg) := by
    simp only [Memory.lookup,change.scopes]; rfl
  have read := readCapacity (p := p) "54:25" name
    ((paid_prior h (by simp [arg]) (by simp [arg])).trans (g.capacity 4)) live.destroyed.runtime
  have scope : Scoped (g.charged b) := ⟨{},_,change.scopes,by simp⟩
  have size := paid_size h
  have alloc := allocate read scope (by rw [size];simp [table])
    (by rw [size]; unfold table;omega) legal
  unfold addr at alloc
  rw [size] at alloc
  exact alloc

theorem new_prior (h : PlanAt g.f.before g.r b) (lt : j < g.table) :
    (g.allocated b).blocks[j]? = (g.charged b).blocks[j]? := by
  simp only [allocated,install,Array.getElem?_push,paid_size h,ite_eq_right (Nat.ne_of_lt lt)]

theorem stored_prior (h : PlanAt g.f.before g.r b) (lt : j < g.table)
    (ne : g.f.site.data.block ≠ j) :
    (g.stored b).blocks[j]? = (g.charged b).blocks[j]? := by
  simp only [stored,Site.bindTable,put,Array.getElem?_setIfInBounds_ne ne,new_prior h lt]

theorem site (h : PlanAt g.f.before g.r b) :
    Inside (g.allocated b) g.f.site g.initial .constructing := by
  have same (j : Nat) (lo : g.f.bs.size ≤ j) (hi : j < g.f.bs.size+7) :
      (g.allocated b).blocks[j]? = g.inside.blocks[j]? :=
    (new_prior h (by unfold table;omega)).trans (paid_prior h lo hi)
  have rt : (g.allocated b).constantFloor = none := (paid h).1.destroyed.runtime
  refine ⟨(active h).transport ?_ rt,g.self,?_,?_⟩
  · intro j owned _
    exact same j owned.1 (Nat.lt_of_le_of_lt owned.2 (by simp [Fresh.site]))
  · simp only [Memory.lookup,allocated,install,(paid h).2.scopes]; rfl
  · apply loadReceiver
    exact (same _ (by simp [self]) (by simp [self])).trans (g.receiver 4)

theorem assign_step (h : PlanAt g.f.before g.r b) (room : g.f.bs.size+9 ≤ 2^31)
    (legal : g.cap ≤ limit) : Exec p assign (g.charged b) (g.stored b) :=
  Exec.discard (assign_after (new_slots h room legal) ((site h).data "54:5") (site h).vector.data)

theorem stored_size (h : PlanAt g.f.before g.r b) :
    (g.stored b).blocks.size = g.f.bs.size+9 := by
  simp only [stored,Site.bindTable,put,allocated,install,Array.size_setIfInBounds,
    Array.size_push,paid_size h]; rfl

theorem stored_exit (h : PlanAt g.f.before g.r b) : g.Returning (g.stored b) := by
  refine ⟨(paid h).2.scopes,?_,?_⟩
  · rw [stored_prior h (by simp [table,self]) (by simp [self,Fresh.site,Site.data]),
      paid_prior h (by simp [self]) (by simp [self])]
    exact g.receiver 4
  · rw [stored_prior h (by simp [table,arg]) (by simp [arg,Fresh.site,Site.data]),
      paid_prior h (by simp [arg]) (by simp [arg])]
    exact g.capacity 4

theorem stored_vector (h : PlanAt g.f.before g.r b) :
    VectorAt (g.stored b) g.f.site g.state .constructing := (site h).vector.bindTable g.table

theorem stored_table (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap) (legal : g.cap ≤ limit) :
    LiveTable (g.stored b) g.table (PointerArray.empty trackedTy g.cap) [] g.cap := by
  have rt := (paid h).1.destroyed.runtime
  have t := LiveTable.fresh (m := g.charged b) (by rw [paid_size h]; simp [table]) rt pos legal
  rw [paid_size h] at t
  refine ⟨pos,legal,t.space,t.table.transport ?_ rt⟩
  simp [stored,Site.bindTable,put,Site.data,Fresh.site,table,allocated]

end Growth
end Theseus.Library.Mini
