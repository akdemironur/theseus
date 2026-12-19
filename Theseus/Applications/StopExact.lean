import Theseus.Applications.StopProof
import Theseus.Applications.StopWitness

namespace Theseus.Applications.Stop
open Framework.Boundary Logic

private theorem exactStop {p : Program} (spec : VerifiedMain p (fun _ => False) (· = reason))
    (witness : OutcomeOf p (.terminated reason)) (o : Outcome) :
    OutcomeOf p o ↔ o = .terminated reason := by
  refine ⟨fun h => ?_,fun eq => eq.symm ▸ witness⟩
  have ok := spec.outcome h
  cases o with
  | terminated _ => exact congrArg Outcome.terminated ok
  | _ => exact False.elim ok

theorem strictExact (o : Outcome) : OutcomeOf strict o ↔ o = .terminated reason :=
  exactStop strictMain strictReached o

theorem gateExact (o : Outcome) : OutcomeOf gate o ↔ o = .terminated reason :=
  exactStop gateMain gateReached o

theorem permittedExact (o : Outcome) : OutcomeOf permitted o ↔ o = .normal 38 :=
  ⟨permittedMain.only,fun eq => eq.symm ▸ permittedReached⟩

theorem declinedExact (o : Outcome) : OutcomeOf declined o ↔ o = .normal 34 :=
  ⟨declinedMain.only,fun eq => eq.symm ▸ declinedReached⟩

theorem outerCannotCatch (Q : Int → Prop) :
    ¬ VerifiedMain strict Q (fun _ => False) ∧ ¬ VerifiedMain gate Q (fun _ => False) :=
  ⟨fun h => h.outcome strictReached,fun h => h.outcome gateReached⟩

theorem catchCannotStop :
    ¬ VerifiedMain permitted (fun _ => False) (· = reason) ∧
    ¬ VerifiedMain declined (fun _ => False) (· = reason) :=
  ⟨fun h => h.outcome permittedReached,fun h => h.outcome declinedReached⟩

end Theseus.Applications.Stop
