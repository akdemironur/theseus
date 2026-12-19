import Theseus.Applications.ChainCallerNative
import Theseus.Applications.ChainCallerWitness
import Theseus.Library.IntList.Witness

namespace Theseus.Applications.Lists
open Library.IntList

theorem exactFirst (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨verified.only, fun eq => eq.symm ▸ witness⟩

theorem exactOther (o : Outcome) : OutcomeOf interleaved o ↔ o = .normal 17 :=
  ⟨verifiedOther.only, fun eq => eq.symm ▸ reachable⟩

end Theseus.Applications.Lists
