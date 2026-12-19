import Theseus.Library.Mini.Links
import Theseus.Library.Mini.ReserveRules

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris

example : Reserve.Spec program concrete concretePlan := Reserve.implementation linked

variable {γ : GName} {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {n : Int}
  {k : Code} {vs : Stack} (live : Layout m s q) (valid : PlanLayout m q.plan)
  (legal : b.Legal) (guarded : m.blocks[0]? = some none) (fit : Fits n) (ordinary : Object.Ordinary k)
  (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
  (room : m.blocks.size+9*q.size+26 ≤ 2^31)

include live valid legal guarded fit ordinary safe room

-- When a positive copy budget runs out before the final element, the
-- public rule yields rollback, including the cleanup observation word.
example (grow : n > q.cap) (small : n ≤ limit) (allocate : b.allocations < 0)
    (positive : 0 < b.copies) (short : b.copies < q.size) :
    Invocation γ program reserveName [.ptr s.loc,.num n] m (usingPlan concrete concretePlan γ s q b)
      k vs (Grow.refusedCopy concrete concretePlan γ m s q b none 2) := by
  have rule := Reserve.implementation linked (γ := γ) (vs := vs) live valid legal guarded fit
    ordinary safe room
  have no : ¬ Grow.Enough (b.spend .allocation) (Grow.count q none) := by
    rw [show b.spend .allocation = b from Budget.disabled allocate]
    change ¬(_ ∧ (b.copies < 0 ∨ (q.size : Int) ≤ b.copies))
    omega
  rw [Reserve.post,ite_eq_right (Int.not_lt.mpr small),ite_eq_left grow,
    Grow.post,ite_eq_right (Int.ne_of_lt allocate),ite_eq_right no] at rule
  exact rule

-- Any plan, including one with zero credits, is permitted when capacity
-- is already sufficient, including for negative signed requests.
example (le : n ≤ q.cap) :
    Invocation γ program reserveName [.ptr s.loc,.num n] m (usingPlan concrete concretePlan γ s q b)
      k vs (Reserve.unchanged concrete concretePlan γ m s q b) := by
  have rule := Reserve.implementation linked (γ := γ) (vs := vs) live valid legal guarded fit
    ordinary safe room
  have small : n ≤ limit := by have := live.legal.limit; omega
  rw [Reserve.post,ite_eq_right (Int.not_lt.mpr small),ite_eq_right (Int.not_lt.mpr le)] at rule
  exact rule
