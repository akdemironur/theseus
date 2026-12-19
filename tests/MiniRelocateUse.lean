import Theseus.Library.Mini.Links
import Theseus.Library.Mini.RelocateRules

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris

example : Relocate.Spec program concrete concretePlan := Relocate.implementation linked

variable {γ : GName} {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {n : Int}
  {k : Code} {vs : Stack} (live : Layout m s q) (valid : PlanLayout m q.plan)
  (legal : b.Legal) (guarded : m.blocks[0]? = some none) (fit : Fits n) (ordinary : Object.Ordinary k)
  (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
  (room : m.blocks.size+9*q.size+26 ≤ 2^31)

include live valid legal guarded fit ordinary safe room

-- An arbitrary affordable growth succeeds with no copy credits.
example (large : n > q.cap) (small : n ≤ limit)
    (credits : (q.size : Int) < b.allocations) :
    Invocation γ program reserveMoveName [.ptr s.loc,.num n] m (usingPlan concrete concretePlan γ s q b)
      k vs (Relocate.completed concrete concretePlan γ m s q b n.toNat) := by
  have rule := Relocate.implementation linked (γ := γ) (vs := vs) live valid legal guarded fit
    ordinary safe room
  rw [Relocate.post,ite_eq_right (Int.not_lt.mpr small),ite_eq_right (Int.not_le.mpr large),
    ite_eq_right (show b.allocations ≠ 0 by omega),ite_eq_left (show Relocate.Enough b q.size from .inr credits)] at rule
  exact rule

-- A failure on the last check still returns every old borrow.
example (large : n > q.cap) (small : n ≤ limit) (nonempty : 0 < q.size)
    (credits : b.allocations = q.size) :
    Invocation γ program reserveMoveName [.ptr s.loc,.num n] m (usingPlan concrete concretePlan γ s q b)
      k vs (Relocate.failed concrete concretePlan γ m s q b) := by
  have rule := Relocate.implementation linked (γ := γ) (vs := vs) live valid legal guarded fit
    ordinary safe room
  rw [Relocate.post,ite_eq_right (Int.not_lt.mpr small),ite_eq_right (Int.not_le.mpr large),
    ite_eq_right (show b.allocations ≠ 0 by omega),
    ite_eq_right (show ¬Relocate.Enough b q.size by unfold Relocate.Enough;omega)] at rule
  exact rule

example (large : n > q.cap) (small : n ≤ limit) (empty : b.allocations = 0) :
    Invocation γ program reserveMoveName [.ptr s.loc,.num n] m (usingPlan concrete concretePlan γ s q b)
      k vs (rejected concrete concretePlan γ m s q b 10 71) := by
  have rule := Relocate.implementation linked (γ := γ) (vs := vs) live valid legal guarded fit
    ordinary safe room
  rw [Relocate.post,ite_eq_right (Int.not_lt.mpr small),ite_eq_right (Int.not_le.mpr large),
    ite_eq_left empty] at rule
  exact rule

omit live valid legal guarded fit ordinary safe room in
example {out : Memory} {u : Mini.State} {i d : Nat} {x : Item}
    (done : Grow.Completed m out s q u d) (old : q.Borrow i x) (j : Nat) : ¬u.Borrow j x :=
  done.invalidates old j
