import Theseus.Library.Mini.CounterAPI
import Theseus.Library.Mini.PlanStep
import Theseus.Library.Mini.PlanView

/-! A write is confined to one of the budget fields. It can change
the failure schedule without changing the destruction count. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {r : Plan} {b : Budget} {e : Expr}
  {i j : Info} {c : Charge} {n : Int}

def Charge.setting (c : Charge) (m : Memory) (r : Plan) (b : Budget) (n : Int) :=
  put m (c.address r) (c.cell r b) (.num n)

theorem PlanAt.setting (h : PlanAt m r b) : PlanAt (c.setting m r b n) r (b.replace c n) := by
  cases c
  · exact .build (h.layout.direct.transport
      (by simp [Charge.setting,put,Charge.address,Plan.loc]) h.layout.direct.runtime)
      (h.allocations.after (w := .num n) trivial)
      (h.copies.transport (by simp [Charge.setting,put,Charge.address,Plan.copies]) h.copies.runtime)
      (h.destroyed.transport (by simp [Charge.setting,put,Charge.address,Plan.destroyed]) h.destroyed.runtime)
  · exact .build (h.layout.direct.transport
      (by simp [Charge.setting,put,Charge.address,Plan.loc]) h.layout.direct.runtime)
      (h.allocations.transport (by simp [Charge.setting,put,Charge.address,Plan.allocations]) h.allocations.runtime)
      (h.copies.after (w := .num n) trivial)
      (h.destroyed.transport (by simp [Charge.setting,put,Charge.address,Plan.destroyed]) h.destroyed.runtime)

theorem PlanAt.counter (h : PlanAt m r b) (self : Eval p e m (.loc r.loc) m) :
    Eval p (.member i e c.id) m (.loc (c.address r)) m := by
  cases c
  · exact Eval.member self (h.layout.direct.member (f := ⟨"d0",false,some r.allocations,0⟩) rfl rfl)
  · exact Eval.member self (h.layout.direct.member (f := ⟨"d1",false,some r.copies,4⟩) rfl rfl)

theorem PlanAt.counter_read (h : PlanAt m r b) (self : Eval p e m (.loc r.loc) m) :
    Eval p (destructionCount e i j) m (.num b.destroyed) m :=
  eval_read (Eval.member self (h.layout.direct.member (f := ⟨"d2",false,some r.destroyed,8⟩) rfl rfl))
    h.destroyed (by simp)

theorem counters (p : Program) : Counters p concretePlan := by
  constructor
  · intro γ m r b e rhs i n k vs c live self value _
    rw [show concretePlan.own = budget from rfl]
    refine Rule.inspect (budget.read (b := b) (m := m) (q := r) live) ?_
    intro h
    have store : Exec p (c.assign e rhs i) m (c.setting m r b n) :=
      Exec.discard (eval_assign value (h.counter self) (c.slot h))
    have post := h.setting (c := c) (n := n)
    have step : Changes m (c.setting m r b n) 0 r.owns :=
      Changes.write (c.slot h) _ (by cases c <;> simp [Charge.address,Plan.owns])
    refine Rule.lift (out := c.setting m r b n) (exit := .fall) (store k vs) ?_
    iintro H
    imod budget.exchange h post (fun j away lt => step.same j lt away) $$ H with ⟨W,B⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,step,post.layout⟩
  · intro γ m r b e i j live self
    rw [show concretePlan.own = budget from rfl]
    refine (budget.read live).trans ?_
    iintro %h
    ipureintro
    exact h.counter_read self

end Theseus.Library.Mini
