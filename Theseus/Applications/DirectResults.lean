import Theseus.Applications.DirectLinks
import Theseus.Applications.SignedWitness
import Theseus.Logic.Witnesses
import Theseus.Trial.Dial.Witness

namespace Theseus.Applications
open Logic

theorem referenceDirectExact (o : Outcome) : OutcomeOf reference o ↔ o = .normal 82 :=
  ⟨referenceDirectVerified.only, fun h => h.symm ▸ reference_witness⟩

theorem dialDirectExact (o : Outcome) : OutcomeOf Trial.Dial.program o ↔ o = .normal 15 :=
  ⟨dialDirectVerified.only, fun h => h.symm ▸ Trial.Dial.witness⟩

theorem signedDirectExact (o : Outcome) : OutcomeOf signedProgram o ↔ o = .normal 20 :=
  ⟨signedDirectVerified.only, fun h => h.symm ▸ signedWitness⟩

end Theseus.Applications
