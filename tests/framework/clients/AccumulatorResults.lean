import AccumulatorLink
import AccumulatorAlternativeLink
import AccumulatorWitness

/-! Join the universal client results and the separately checked
    executions. Each equivalence concerns that particular main. -/
namespace Accumulator.Client
open Theseus Theseus.Logic

theorem stepA_exact (o : Outcome) : OutcomeOf Pair.clientStepA o ↔ o = .normal 4 :=
  ⟨Single.stepVerified.only,fun eq => eq.symm ▸ Reachable.stepA⟩

theorem stepAlternative_exact (o : Outcome) : OutcomeOf Pair.clientStepAlternative o ↔ o = .normal 4 :=
  ⟨Double.stepVerified.only,fun eq => eq.symm ▸ Reachable.stepAlternative⟩

theorem refuseA_exact (o : Outcome) : OutcomeOf Pair.clientRefuseA o ↔ o = .normal 10 :=
  ⟨Single.refuseVerified.only,fun eq => eq.symm ▸ Reachable.refuseA⟩

theorem refuseAlternative_exact (o : Outcome) :
    OutcomeOf Pair.clientRefuseAlternative o ↔ o = .normal 10 :=
  ⟨Double.refuseVerified.only,fun eq => eq.symm ▸ Reachable.refuseAlternative⟩

/-- Ignoring a successful advance, or incrementing on refusal, would
    contradict the observed execution in either implementation. -/
theorem rejectNoChange :
    ¬ VerifiedMain Pair.clientStepA (· = 3) (fun _ => False) ∧
    ¬ VerifiedMain Pair.clientStepAlternative (· = 3) (fun _ => False) :=
  ⟨fun bad => (by decide : (4 : Int) ≠ 3) (Outcome.normal.inj (bad.only Reachable.stepA)),
   fun bad => (by decide : (4 : Int) ≠ 3) (Outcome.normal.inj (bad.only Reachable.stepAlternative))⟩

theorem rejectAtEleven :
    ¬ VerifiedMain Pair.clientRefuseA (· = 11) (fun _ => False) ∧
    ¬ VerifiedMain Pair.clientRefuseAlternative (· = 11) (fun _ => False) :=
  ⟨fun bad => (by decide : (10 : Int) ≠ 11) (Outcome.normal.inj (bad.only Reachable.refuseA)),
   fun bad => (by decide : (10 : Int) ≠ 11)
     (Outcome.normal.inj (bad.only Reachable.refuseAlternative))⟩

#print axioms stepA_exact
#print axioms stepAlternative_exact
#print axioms refuseA_exact
#print axioms refuseAlternative_exact
#print axioms rejectNoChange
#print axioms rejectAtEleven
end Accumulator.Client
