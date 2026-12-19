import Theseus.Library.Mini.GrowRun
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini

variable {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {k : Code} {vs : Stack}
  {i : Info} {n : Nat} {last : Option Item} (h : Ready m s q)
  (plan : PlanAt m q.plan b) (legal : b.Legal) (guarded : m.blocks[0]? = some none)
  (input : Grow.Input Tracked.Members m s q last) (pos : 0 < n) (le : n ≤ limit)
  (space : Grow.count q last ≤ n) (ordinary : Object.Ordinary k)
  (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
  (room : m.blocks.size+9*q.size+24 ≤ 2^31)

include h plan legal guarded input pos le space ordinary safe room

-- With both checks disabled, growth commits, invalidates every old
-- borrow and returns fresh storage for the exact requested contents.
example (alloc : b.allocations < 0) (copies : b.copies < 0) :
    ∃ (out : Memory) (v : Mini.State), v.contents = Grow.desired q last ∧ v.cap = n ∧
      Segment program (.live (.invoke i growName [0,1,2] :: k)
        (.ptr (Grow.arg last) :: .num n :: .ptr s.loc :: vs) m)
        (.live k (.unit :: vs) out) (Grow.completedEvents m q.items) ∧
      Ready out s v ∧ PlanAt out q.plan (counted b q.items) ∧ Expired m out q.dynamic ∧
      (∀ i x, q.Borrow i x → ∀ j, ¬v.Borrow j x) ∧ (Grow.completedEvents m q.items).Nodup := by
  have result := Grow.run (i := i) (order := [0,1,2]) (vs := vs)
    (stack := .ptr (Grow.arg last) :: .num n :: .ptr s.loc :: vs)
    linked h plan legal guarded input pos le space rfl ordinary safe room
  have pay : b.spend .allocation = b := Budget.disabled alloc
  rcases result with ⟨no,_⟩|⟨_,⟨v,out,paid,passes,_,contents,cap,run,change,next,budget,once⟩|
    ⟨_,_,_,_,_,_,_,_,passes,stop,_⟩⟩
  · omega
  · rw [pay] at passes
    obtain ⟨a,c,d⟩ := passes.balance
    have same : paid = b := by
      unfold Copy.Debited at a c
      cases paid
      cases b
      simp only [Budget.mk.injEq] at *
      omega
    exact ⟨out,v,contents,cap,run,next,same ▸ budget,change.expired,
      fun _ _ borrow => change.invalidates borrow,once⟩
  · rw [pay] at passes
    obtain ⟨a,c,_⟩ := passes.balance
    unfold Copy.Debited at a c
    cases stop <;> omega

-- The caller's local reference does not schedule a second destructor
-- for *this. One additional event is the now-empty temporary.
omit h plan legal guarded input pos le space ordinary safe room in
example : (Grow.completedEvents m q.items).length = q.size+1 := by
  simp [Grow.completedEvents,releases,Mini.State.size]
