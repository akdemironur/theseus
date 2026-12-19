import Theseus.Library.Unique.Client
import Theseus.Library.Unique.ClientEntry
import Theseus.Library.Unique.Implementation
import Theseus.Logic.Normal

namespace Theseus.Library.Unique
open Logic

theorem completeA : Caller.Complete programA 42 :=
  Client.first_owner entryA (implementation linkA)

theorem verifiedA : VerifiedMain programA (· = 42) (fun _ => False) :=
  Client.callerA entryA (implementation linkA)

theorem safeA : NormalResult programA 42 := verifiedA.normal

theorem onlyA {o : Outcome} (path : OutcomeOf programA o) : o = .normal 42 :=
  verifiedA.only path

theorem completeB : Caller.Complete programB 20 :=
  Client.second_owner entryB (implementation linkB)

theorem verifiedB : VerifiedMain programB (· = 20) (fun _ => False) :=
  Client.callerB entryB (implementation linkB)

theorem safeB : NormalResult programB 20 := verifiedB.normal

theorem onlyB {o : Outcome} (path : OutcomeOf programB o) : o = .normal 20 :=
  verifiedB.only path

end Theseus.Library.Unique
