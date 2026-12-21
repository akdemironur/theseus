import GrowthOperation
import Theseus.Library.Mini.FailureIndex

/-! Consequences of the exact operation for symbolic budgets, including
    failures at a positive index. Counter observations are conditional on
    a nonsaturating bill. The retired word itself is always exact. -/
noncomputable section
namespace GrowthReplay
open Theseus Library Library.Mini Mini.Grow Logic Logic.Indexed Iris
variable {m out : Memory} {s : Site} {q : Mini.State} {b : Budget} {n i : Nat}
  {last : Option Item} {x : Item} {code : Int} {e : Exit} {w : Word} {rights : GName → Assertion}

theorem aliased (arg : q.Borrow i x) : Input Tracked.Members m s q (some x) :=
  .inl ⟨i,arg⟩

structure Original (m out : Memory) (s : Site) (q : Mini.State) : Prop where
  state : Ready out s q
  kept : ∀ j, q.owns s j → out.blocks[j]? = m.blocks[j]?
  designations : ∀ {i x}, q.Borrow i x → Projection out x

theorem original {d j : Nat} (old : Ready m s q) (change : RolledBack m out q.plan d j code)
    (after : Ready out s q) : Original m out s q :=
  ⟨after,fun r own => change.effect.same _ (old.present (.inl own)) (old.layout.external r own),
    fun borrow => after.inspect borrow⟩

theorem tableRefusal (reply : Reply m s q b n last e out w rights) (old : Ready m s q)
    (empty : b.allocations = 0) :
    e = .raised (Catch.object (m.blocks.size+11)) ∧ w = [] ∧
    RolledBack m out q.plan 12 (m.blocks.size+11) 71 ∧
    Original m out s q ∧ PlanAt out q.plan b ∧
    rights = FailedOwn s q b (m.blocks.size+11) 71 := by
  cases reply with
  | table _ rollback kept same => exact ⟨rfl,rfl,rollback,original old rollback kept,same,rfl⟩
  | success funded | rolled funded => contradiction

theorem refusal (reply : Reply m s q b n last e out w rights) (old : Ready m s q)
    (atIndex : History.FailureAt b i code) (position : i < count q last)
    (fit : b.destroyed+i ≤ 2147483647) :
    Original m out s q ∧ w.Nodup ∧ w.length = i+1 ∧
    ∃ (v : Mini.State) (cost : Nat) (charged : Budget),
      let j := m.blocks.size+13+7*i+cost
      (cost = 2 ∧ code = 71 ∨ cost = 7 ∧ code = 72) ∧
      e = .raised (Catch.object j) ∧ w = events m v.items ∧
      v.size = i ∧ v.contents = q.contents.take i ∧
      RolledBack m out q.plan (16+9*i+cost) j code ∧
      (∀ r, v.owns (tempSite m) r → out.blocks[r]? = some none) ∧
      PlanAt out q.plan charged ∧ charged.destroyed = b.destroyed+i ∧
      rights = FailedOwn s q charged j code := by
  cases reply with
  | table zero => exact (atIndex.charged zero).elim
  | success _ bill len =>
    have := (atIndex.balance bill).1
    omega
  | @rolled _ v paid final d result _ _ vals bill stop change after charged once dead =>
    obtain ⟨rfl,rfl,counted⟩ := atIndex.stop bill stop
    refine ⟨original old change after,once,?_,v,d,_,?_,rfl,rfl,rfl,vals,change,dead,charged,?_,rfl⟩
    · simp [events,releases,State.size]
    · cases stop <;> simp
    · rw [Caller.destruction_bill final v.items (by rw [counted];exact fit)]
      simp only [counted,State.size]


theorem noStrongBudget (reply : Reply m s q b n last e out w rights) (old : Ready m s q)
    (atIndex : History.FailureAt b i code) (position : i < count q last)
    (fit : b.destroyed+i ≤ 2147483647) (positive : 0 < i) : ¬PlanAt out q.plan b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,charged,paid,_⟩ := refusal reply old atIndex position fit
  intro restored
  have left := charged.destroyed.load (by intro bad;cases bad)
  have right := restored.destroyed.load (by intro bad;cases bad)
  have eq := Value.num.inj (Except.ok.inj (left.symm.trans right))
  omega

theorem noLostEntry (reply : Reply m s q b n last e out w rights) (old : Ready m s q)
    (atIndex : History.FailureAt b i code) (position : i < count q last)
    (fit : b.destroyed+i ≤ 2147483647) (wrong : Word) (omission : wrong.length ≤ i) : w ≠ wrong := by
  have len := (refusal reply old atIndex position fit).2.2.1
  rintro rfl
  omega

theorem publish (reply : Reply m s q b n last e out w rights) (funds : b.allocations ≠ 0)
    (copies : Enough (b.spend .allocation) (count q last)) :
    e = .value .unit ∧ w = completedEvents m q.items ∧ w.Nodup ∧
    ∃ (v : Mini.State) (paid : Budget),
      Ready out s v ∧ v.contents = desired q last ∧ v.cap = n ∧ v.size = count q last ∧
      Completed m out s q v (17+7*v.size+2*q.size) ∧
      (∀ {i x}, q.Borrow i x → ∀ j, ¬v.Borrow j x) ∧
      Copy.Passed (b.spend .allocation) v.size paid ∧
      PlanAt out q.plan (counted paid q.items) ∧ rights = Own s v (counted paid q.items) := by
  cases reply with
  | table zero => contradiction
  | rolled _ short _ bill halt =>
    exact (Applications.Rebuild.insufficient bill halt short copies).elim
  | success _ bill len vals cap change after charge once =>
    exact ⟨rfl,rfl,once,_,_,after,vals,cap,len,change,fun borrow => change.invalidates borrow,
      bill,charge,rfl⟩

/-- A returned value alone cannot justify reusing a successful
    publication history for a failed operation with the same old size. -/
theorem noSwappedWord (reply : Reply m s q b n last e out w rights) (old : Ready m s q)
    (atIndex : History.FailureAt b i code) (position : i < count q last)
    (fit : b.destroyed+i ≤ 2147483647) (positive : 0 < i) :
    w ≠ completedEvents m q.items := by
  obtain ⟨_,_,_,v,_,_,_,_,order,_,_⟩ := refusal reply old atIndex position fit
  rw [order]
  intro bad
  cases list : q.items.reverse with
  | nil =>
    have zero : q.size = 0 := by simp [State.size,List.reverse_eq_nil_iff.mp list]
    have := count_max q last
    omega
  | cons a tail =>
    simp only [completedEvents,events,releases,list,List.map_cons,List.cons_append] at bad
    have key := congrArg RollbackTrace.Ticket.dtor
      (RollbackTrace.Event.entered.inj (List.cons.inj bad).1)
    exact (by decide : dtorName ≠ trackedDtorName) key

#print axioms refusal
#print axioms noStrongBudget
#print axioms publish
end GrowthReplay
