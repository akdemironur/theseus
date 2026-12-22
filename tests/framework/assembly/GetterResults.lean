import Getter
import CombinedWitness

/-! The independent imported execution supplies the reverse implications. -/
namespace ShiftedGetter
open Theseus Logic RollbackTrace Combined

theorem result (o : Outcome) : OutcomeOf Pair.clientBA o ↔ o = .normal 7 :=
  ⟨verified.only,fun eq => eq.symm ▸ Reachable.ba⟩

theorem trace (w : Word) (o : Outcome) :
    Walk Pair.clientBA .all (initial Pair.clientBA) w (.final o) ↔
    w = Reachable.entries ∧ o = .normal 7 := by
  refine ⟨complete.observes,?_⟩
  rintro ⟨rfl,rfl⟩
  exact Reachable.walkBA

#print axioms result
#print axioms trace
end ShiftedGetter
