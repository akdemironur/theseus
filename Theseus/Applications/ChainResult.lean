import Theseus.Applications.ChainLink
import Theseus.Library.IntList.Witness

namespace Theseus.Applications.Nodes
open Library.IntList

theorem answer (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨only,fun h => h.symm ▸ witness⟩

end Theseus.Applications.Nodes
