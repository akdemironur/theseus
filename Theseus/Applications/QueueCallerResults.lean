import Theseus.Applications.QueueCallerLink
import Theseus.Library.Queue.Witness

namespace Theseus.Applications.Bounded
open Library.Queue Logic

theorem answerA (o : Outcome) : OutcomeOf clientA o ↔ o = .normal 0 :=
  ⟨automaticA.only,fun h => h.symm ▸ witnessA⟩

theorem answerB (o : Outcome) : OutcomeOf clientB o ↔ o = .normal 20 :=
  ⟨automaticB.only,fun h => h.symm ▸ witnessB⟩

end Theseus.Applications.Bounded
