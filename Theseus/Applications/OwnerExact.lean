import Theseus.Applications.OwnerWitness
import Theseus.Applications.OwnerClientLink
import Theseus.Library.Unique.Witness

namespace Theseus.Applications.Owning
open Library.Unique

theorem exactA (o : Outcome) : OutcomeOf programA o ↔ o = .normal 42 :=
  ⟨verifiedA.only, fun eq => eq.symm ▸ witnessA⟩

theorem exactB (o : Outcome) : OutcomeOf programB o ↔ o = .normal 20 :=
  ⟨verifiedB.only, fun eq => eq.symm ▸ witnessB⟩

theorem exactC (o : Outcome) : OutcomeOf interleaved o ↔ o = .normal 47 :=
  ⟨verifiedC.only, fun eq => eq.symm ▸ reachable⟩

end Theseus.Applications.Owning
