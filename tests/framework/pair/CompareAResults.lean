import CompareObservable
import CompareAManual
import CompareAMatch
import AccumulatorWitness

namespace Accumulator.Baseline
open Theseus Logic RollbackTrace Client Iris Iris.BI
local bi (IProp CppGF)

abbrev Result (p : Program) (z : Int) (slots : Nat) :=
  Pair.Observed p (Complete p z slots) z []

theorem finish {p : Program} {z : Int} {slots : Nat}
    (run : Complete p z slots) (witness : OutcomeOf p (.normal z)) : Result p z slots := by
  refine Pair.observe run run.verified ?_ witness
  intro w o path
  refine closed_post (Φ := fun v out => iprop(⌜v = [] ∧ out = .normal z⌝)) ?_ path .rfl
  intro γ
  apply run
  intro out scopes _ _
  have empty : out.actions = [] := by simp [Memory.actions,scopes,Memory.interleaveExits]
  apply (Arguments.mainReturn empty).wp
  apply wp_end
  iintro _
  ipureintro
  exact ⟨rfl,rfl⟩

theorem stepD : Result Pair.clientStepA 4 7 := finish Single.stepComplete Reachable.stepA
theorem stepM : Result Pair.clientStepA 4 7 := finish stepManual Reachable.stepA
theorem stepG : Result Pair.clientStepA 4 7 := finish stepMatched Reachable.stepA
theorem refuseD : Result Pair.clientRefuseA 10 8 := finish Single.refuseComplete Reachable.refuseA
theorem refuseM : Result Pair.clientRefuseA 10 8 := finish refuseManual Reachable.refuseA
theorem refuseG : Result Pair.clientRefuseA 10 8 := finish refuseMatched Reachable.refuseA

#print axioms finish
#print axioms stepD
#print axioms stepM
#print axioms stepG
#print axioms refuseD
#print axioms refuseM
#print axioms refuseG
end Accumulator.Baseline
