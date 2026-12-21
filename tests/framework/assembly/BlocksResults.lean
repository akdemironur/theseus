import BlocksInstall
import CombinedWitness

/-! Reachability enters after both applications. -/
namespace Blocks
open Theseus Logic RollbackTrace Combined

theorem outcomeAB (o : Outcome) : OutcomeOf Pair.clientAB o ↔ o = .normal 7 :=
  ⟨verifiedAB.only,fun eq => eq.symm ▸ Reachable.ab⟩

theorem outcomeBA (o : Outcome) : OutcomeOf Pair.clientBA o ↔ o = .normal 7 :=
  ⟨verifiedBA.only,fun eq => eq.symm ▸ Reachable.ba⟩

theorem walkAB (w : Word) (o : Outcome) :
    Walk Pair.clientAB .all (initial Pair.clientAB) w (.final o) ↔
    w = Reachable.entries ∧ o = .normal 7 := by
  refine ⟨first.observes,?_⟩
  rintro ⟨rfl,rfl⟩
  exact Reachable.walkAB

theorem walkBA (w : Word) (o : Outcome) :
    Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o) ↔
    w = Reachable.entries ∧ o = .normal 7 := by
  refine ⟨second.observes,?_⟩
  rintro ⟨rfl,rfl⟩
  exact Reachable.walkBA

theorem same (w : Word) (o : Outcome) :
    Walk Pair.clientAB .all (initial Pair.clientAB) w (.final o) ↔
    Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o) :=
  (walkAB w o).trans (walkBA w o).symm

#print axioms outcomeAB
#print axioms outcomeBA
#print axioms walkAB
#print axioms walkBA
#print axioms same
end Blocks
