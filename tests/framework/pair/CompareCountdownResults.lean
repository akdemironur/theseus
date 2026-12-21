import CompareCountdownLink
import EqualWitness

/-! Each linked client yields the same live cut, all-prefix safety, the
    projected history on every completed path and a reachable result. -/
namespace Accumulator.Comparison
open Theseus Logic Logic.Indexed Client Client.Capacity Iris Iris.BI
local bi (IProp CppGF)

structure Observed (p : Program) (z : Int) (slots : Nat) : Prop where
  complete : Complete p z slots
  checked : VerifiedMain p (· = z) (fun _ => False)
  safe : NormalResult p z
  history : ∀ w o, RollbackTrace.Walk p .all (initial p) w (.final o) →
    o = .normal z ∧ w = []
  outcome : ∀ o, OutcomeOf p o ↔ o = .normal z

theorem observe {p : Program} {z : Int} {slots : Nat} (run : Complete p z slots)
    (witness : OutcomeOf p (.normal z)) : Observed p z slots := by
  have verified := run.verified
  refine ⟨run,verified,verified.normal,?_,fun _ => ⟨verified.only,fun eq => eq.symm ▸ witness⟩⟩
  intro w o path
  refine closed_post (Φ := fun v out => iprop(⌜out = .normal z ∧ v = []⌝)) ?_ path .rfl
  intro γ
  apply run
  intro out scopes _ _
  have empty : out.actions = [] := by simp [Memory.actions,scopes,Memory.interleaveExits]
  apply (Arguments.mainReturn empty).wp
  apply wp_end
  iintro _
  ipureintro
  exact ⟨rfl,rfl⟩

theorem stepD : Observed Pair.equalStep 4 7 := observe stepDirect stepWitness
theorem stepM : Observed Pair.equalStep 4 7 := observe stepManual stepWitness
theorem stepG : Observed Pair.equalStep 4 7 := observe stepMatched stepWitness
theorem refuseD : Observed Pair.equalRefuse 10 8 := observe refuseDirect refuseWitness
theorem refuseM : Observed Pair.equalRefuse 10 8 := observe refuseManual refuseWitness
theorem refuseG : Observed Pair.equalRefuse 10 8 := observe refuseMatched refuseWitness

#print axioms observe
#print axioms stepD
#print axioms stepM
#print axioms stepG
#print axioms refuseD
#print axioms refuseM
#print axioms refuseG
end Accumulator.Comparison
