import Theseus.Library.Ring.Client
import Theseus.Library.Ring.Implementation
import Theseus.Library.Ring.Links
import Theseus.Library.Ring.WeightedSite
import Theseus.Logic.Linking
import Theseus.Logic.Normal

namespace Theseus.Library.Ring
open Logic

theorem weightedComparison : isMethod weighted unequalName = true := rfl

theorem verifiedWeighted : VerifiedMain weighted (· = 50) (fun _ => False) :=
  Linked.link linkWeighted implementation (Client.callerWeighted Client.entryWeightedBody weightedComparison)

theorem safeWeighted : NormalResult weighted 50 := verifiedWeighted.normal

theorem onlyWeighted {o : Outcome} (path : OutcomeOf weighted o) : o = .normal 50 :=
  verifiedWeighted.only path

end Theseus.Library.Ring
