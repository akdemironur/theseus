import Theseus.Library.Mini.Links
import Theseus.Library.Mini.PushRules

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris

example : Push.Spec program concrete concretePlan Tracked.Members := Push.implementation linked

example : Push.Mismatch program concrete concretePlan Tracked.Members := Push.mismatch linked

variable {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {x : Item} {i : Nat}
  {γ : GName} {k : Code} {vs : Stack} (live : Layout m s q) (valid : PlanLayout m q.plan)
  (legal : b.Legal) (guarded : m.blocks[0]? = some none) (borrow : q.Borrow i x)
  (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
  (room : m.blocks.size+9*q.size+26 ≤ 2^31)

include live valid legal guarded borrow ordinary safe room

-- With one allocation and one copy left, appending the same object
-- does not invalidate it if there is space in the current table.
example (allocate : b.allocations = 1) (copy : b.copies = 1) (space : q.size < q.cap) :
    Invocation γ program pushName [.ptr s.loc,.loc x.loc] m (usingPlan concrete concretePlan γ s q b)
      k vs (Push.appended concrete concretePlan γ m s q x b) := by
  have rule := Push.implementation linked (γ := γ) (vs := vs) live valid legal guarded
    (.inl ⟨i,borrow⟩) ordinary safe room
  rw [Push.post,ite_eq_left space,Push.inCapacity,ite_eq_right (by omega),ite_eq_right (by omega)] at rule
  exact rule

-- If all old elements can be copied but the last copy cannot, the
-- extra copy is the alias. The original table and all borrows survive.
example (allocate : b.allocations < 0) (copy : b.copies = q.size)
    (full : q.size = q.cap) (space : q.size < limit) :
    Invocation γ program pushName [.ptr s.loc,.loc x.loc] m (usingPlan concrete concretePlan γ s q b)
      k vs (Grow.refusedCopy concrete concretePlan γ m s q b (some x) 2) := by
  have rule := Push.implementation linked (γ := γ) (vs := vs) live valid legal guarded
    (.inl ⟨i,borrow⟩) ordinary safe room
  have no : ¬Grow.Enough (b.spend .allocation) (Grow.count q (some x)) := by
    rw [show b.spend .allocation = b from Budget.disabled allocate]
    change ¬(_ ∧ (b.copies < 0 ∨ ((q.size+1 : Nat) : Int) ≤ b.copies))
    omega
  rw [Push.post,ite_eq_right (by omega),ite_eq_right (by omega),Grow.post,
    ite_eq_right (Int.ne_of_lt allocate),ite_eq_right no] at rule
  exact rule

-- Successful growth publishes a fresh vector with a new slot for the
-- alias even if the doubled capacity has to be clamped first.
example (allocate : b.allocations < 0) (copy : b.copies < 0)
    (full : q.size = q.cap) (space : q.size < limit) (clamp : limit < 2*q.size) :
    Invocation γ program pushName [.ptr s.loc,.loc x.loc] m (usingPlan concrete concretePlan γ s q b)
      k vs (Grow.completed concrete concretePlan γ m s q b limit (some x) 2) := by
  have rule := Push.implementation linked (γ := γ) (vs := vs) live valid legal guarded
    (.inl ⟨i,borrow⟩) ordinary safe room
  have yes : Grow.Enough (b.spend .allocation) (Grow.count q (some x)) := by
    rw [show b.spend .allocation = b from Budget.disabled allocate]
    exact ⟨.inl allocate,.inl copy⟩
  have next : Push.next q = limit := by unfold Push.next grow; split <;> omega
  rw [Push.post,ite_eq_right (by omega),ite_eq_right (by omega),Grow.post,
    ite_eq_right (Int.ne_of_lt allocate),ite_eq_left yes,next] at rule
  exact rule
