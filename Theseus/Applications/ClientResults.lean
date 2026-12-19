import Theseus.Applications.ClientLinks
import Theseus.Applications.SignedWitness
import Theseus.Logic.Witnesses
import Theseus.Library.Tutorial.Witness
import Theseus.Trial.Witness
import Theseus.Trial.Dial.Witness

/-! Only the existence direction consumes a witness. -/
namespace Theseus.Applications
open Logic

theorem referenceExact (o : Outcome) : OutcomeOf reference o ↔ o = .normal 82 :=
  ⟨referenceVerified.only, fun h => h.symm ▸ reference_witness⟩

theorem penaltyExact (o : Outcome) : OutcomeOf Trial.program o ↔ o = .normal 27 :=
  ⟨penaltyVerified.only, fun h => h.symm ▸ Trial.witness⟩

theorem awardExact (o : Outcome) : OutcomeOf Library.Tutorial.program o ↔ o = .normal 42 :=
  ⟨awardVerified.only, fun h => h.symm ▸ Library.Tutorial.witness⟩

theorem dialExact (o : Outcome) : OutcomeOf Trial.Dial.program o ↔ o = .normal 15 :=
  ⟨dialVerified.only, fun h => h.symm ▸ Trial.Dial.witness⟩

theorem signedExact (o : Outcome) : OutcomeOf signedProgram o ↔ o = .normal 20 :=
  ⟨signedVerified.only, fun h => h.symm ▸ signedWitness⟩

/-- Returning the old value instead of the decremented value changes the sum. -/
theorem signedWrong : ¬ VerifiedMain signedProgram (· = 21) (fun _ => False) := by
  intro proof
  have h := Outcome.normal.inj (proof.only signedWitness)
  contradiction

end Theseus.Applications
