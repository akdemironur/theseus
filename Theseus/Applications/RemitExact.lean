import Theseus.Applications.RemitLink
import Theseus.Applications.RemitWitness

namespace Theseus.Applications.Settlement
open Library.Bonus

theorem exactFirst (o : Outcome) : OutcomeOf payment o ↔ o = .normal 36 :=
  ⟨verified.only, fun eq => eq.symm ▸ witness⟩

theorem exactSecond (o : Outcome) : OutcomeOf paymentAlt o ↔ o = .normal 36 :=
  ⟨verifiedAlt.only, fun eq => eq.symm ▸ witnessAlt⟩

end Theseus.Applications.Settlement
