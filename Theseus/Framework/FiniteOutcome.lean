import Theseus.Framework.FiniteLink

/-! A checked normal result determines every outcome only in the forward
    direction. The reverse implication needs separate positive evidence. -/
namespace Theseus.Framework.Finite
open Logic

theorem onlyWitnessed {p : Program} {n : Int}
    (safe : VerifiedMain p (· = n) (fun _ => False))
    (seen : OutcomeOf p (.normal n)) :
    ∀ o : Outcome, OutcomeOf p o ↔ o = .normal n :=
  fun _ => ⟨safe.only, fun eq => eq.symm ▸ seen⟩

macro "cpp_finite_outcome " cert:term:arg " with " seen:term:arg : tactic =>
  `(tactic| exact onlyWitnessed (Certified.main $cert) $seen)

end Theseus.Framework.Finite
