import Theseus.Library.CatchExchange
import Theseus.Library.Mini.GrowAPI
import Theseus.Library.Mini.GrowRun

/-! Publishing a new backing store consumes the old vector and budget
jointly. On failure the vector is framed unchanged, even though the
exception is below slots retired by the destructor. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {m out : Memory} {s : Site} {q v : State} {b c : Budget} {d n j : Nat}
  {code : Int} {γ : GName}

theorem enough (steps : Copy.Passed b n c) : Enough b n := by
  obtain ⟨a,x,_⟩ := steps.balance
  unfold Copy.Debited at a x
  unfold Enough
  omega

theorem insufficient {i : Nat} {paid : Budget} (steps : Copy.Passed b i paid)
    (stop : Copy.Refused paid d code c) (lt : i < n) : ¬Enough b n := by
  obtain ⟨a,x,_⟩ := steps.balance
  unfold Copy.Debited at a x
  unfold Enough
  cases stop <;> omega

theorem RolledBack.update (step : RolledBack m out q.plan d j code) (h : Ready m s q)
    (plan : PlanAt m q.plan b) (charged : PlanAt out q.plan c) :
    heap γ m ∗ usingPlan concrete concretePlan γ s q b ⊢ |==>
      (heap γ out ∗ usingPlan concrete concretePlan γ s q c ∗ Catch.rights γ j code) := by
  have fresh := step.fresh
  have small := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  have update := Catch.exchange (γ := γ) (planBatch.covers plan)
    (fun _ _ => planBatch.valid charged) (planBatch.unique _ _) (fun _ => planBatch.member)
    step.effect.same fresh (by omega) (fun hit => Nat.not_le_of_lt (h.present (.inr hit)) fresh)
    charged.layout.direct.runtime step.error
  unfold usingPlan
  rw [show concretePlan.own = budget from rfl]
  unfold budget
  iintro ⟨W,V,B⟩
  imod update $$ [$W $B] with ⟨W,B,E⟩
  imodintro
  iframe

theorem Completed.update (step : Completed m out s q v d) (h : Ready m s q)
    (plan : PlanAt m q.plan b) (next : Ready out s v) (charged : PlanAt out q.plan c) :
    heap γ m ∗ usingPlan concrete concretePlan γ s q b ⊢ |==>
      (heap γ out ∗ usingPlan concrete concretePlan γ s v c) := by
  have after : PlanAt out v.plan c := step.shared.symm ▸ charged
  refine usingPlan.exchange h plan next after ?_ step.effect.same
  rintro j ((site|dyn)|pl)
  · exact .inl (.inl (.inl site))
  · exact .inr (step.fresh _ dyn)
  · exact .inl (.inr (step.shared ▸ pl))

end Theseus.Library.Mini.Grow
