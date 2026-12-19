import Theseus.Library.Mini.ReserveAPI
import Theseus.Library.Mini.GrowExchange

/-! Report a newly thrown integer when a failed method has already
retired every private block and only the shared plan could change. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI Theseus.Library.Dynamic Dynamic.Rollback
local bi (IProp CppGF)

variable {p : Program} {m mid : Memory} {s : Site} {q : State} {b c : Budget}
    {d : Nat} {code : Int} {k : Code} {vs : Stack} {start : Theseus.State} {γ : GName}
    {r : Plan} {e : Expr} {i : Info}

theorem throw_int (arg : Eval p e mid (.num code) mid) (ty : e.info.ty = .int)
    (rt : mid.constantFloor = none) (size : mid.blocks.size = d) (room : d < 2^31)
    (safe : escapesCleanup (Catch.object d) k = false) :
    To p (.live (.eval (.raise i (some e)) :: k) vs mid)
      (.live (.propagate (Catch.object d) :: k) vs (install mid (errorBlock code))) := by
  refine To.raiseInt arg ty (by simp [Memory.inConstant,rt]) ?_ safe
  have fits : ¬2^31 ≤ mid.blocks.size := by omega
  simp [Memory.newException,Memory.reserve,fits,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨rfl,by rw [size]⟩

theorem Grow.RolledBack.throw (step : Changes m mid d r.owns) :
    Grow.RolledBack m (install mid (errorBlock code)) r (d+1) (m.blocks.size+d) code := by
  have keep (j) : Kept mid (install mid (errorBlock code)) j := by
    intro lt
    simp [install,Array.getElem?_push,Nat.ne_of_lt lt]
  have sz := step.size
  refine ⟨⟨step.scopes,by simp [install,sz,Nat.add_assoc],?_,?_,?_⟩,
    by omega,by rw [← sz]; simp [install]⟩
  · intro j dead
    have gone := step.dead j dead
    exact (keep _ (Array.getElem?_eq_some_iff.mp gone).choose).trans gone
  · intro j lt no
    exact (keep _ (by omega)).trans (step.same j lt no)
  · intro j lo hi free
    simp only [install,Array.size_push] at hi
    have lt : j < mid.blocks.size := by omega
    exact (keep _ lt).trans (step.retired _ lo lt)

theorem rejected_rule (h : Ready m s q) (plan : PlanAt m q.plan b)
    (run : To p start (.live (.propagate (Catch.object (m.blocks.size+d)) :: k) vs
      (install mid (errorBlock code))))
    (step : Changes m mid d q.plan.owns)
    (after : Ready mid s q) (charged : PlanAt mid q.plan c) :
    Rule γ p start m (usingPlan concrete concretePlan γ s q b) k vs
      (rejected concrete concretePlan γ m s q c d code) := by
  let out := install mid (errorBlock code)
  have keep (j) : Kept mid out j := by
    intro lt
    simp [out,install,Array.getElem?_push,Nat.ne_of_lt lt]
  have next : Ready out s q := after.extend keep after.runtime
  have paid : PlanAt out q.plan c := charged.transport (fun _ _ => keep _) after.runtime
  have back := Grow.RolledBack.throw (code := code) step
  refine Rule.lift (out := out) (exit := .raised (Catch.object (m.blocks.size+d))) (word := []) run ?_
  dsimp only [rejected]
  iintro H
  imod back.update h plan paid $$ H with ⟨W,V,E⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,back,next.layout,paid.layout⟩

theorem reject_unchanged (h : Ready m s q) (plan : PlanAt m q.plan b)
    (run : To p start (.live (.propagate (Catch.object (m.blocks.size+d)) :: k) vs
      (install (Method.padded m d) (errorBlock code)))) :
    Rule γ p start m (usingPlan concrete concretePlan γ s q b) k vs
      (rejected concrete concretePlan γ m s q b d code) :=
  rejected_rule h plan run (Changes.holes _ _ _)
    (h.extend (fun _ lt => Object.holes_at lt d) h.runtime) plan.padded

end Theseus.Library.Mini
