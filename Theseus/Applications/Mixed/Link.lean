import Theseus.Applications.Mixed.Clients
import Theseus.Applications.Owner
import Theseus.Applications.ChainAPI
import Theseus.Logic.Normal

namespace Theseus.Applications.Mixed
open Logic Library Framework.Automatic

theorem chainLink : Header.Linked IntList.library IntList.withValue := by
  constructor <;> first | rfl | decide

theorem ownerLink : Header.Linked Unique.library Unique.withValue := by
  constructor <;> first | rfl | decide

theorem waitingComplete : Complete IntList.withValue 41 := by
  have spec := Nodes.implementation chainLink
  exact waiting ⟨Lists.discharge spec.destroy⟩ spec.construct spec.invoke

theorem tokenComplete : Complete Unique.withValue 42 := by
  have spec := Applications.Owner.implementation ownerLink
  exact token ⟨Owner.discharge spec.destroy⟩ spec.empty spec.get

theorem waitingVerified : VerifiedMain IntList.withValue (· = 41) (fun _ => False) :=
  waitingComplete.verified

theorem tokenVerified : VerifiedMain Unique.withValue (· = 42) (fun _ => False) :=
  tokenComplete.verified

theorem waitingSafe : NormalResult IntList.withValue 41 := waitingVerified.normal
theorem tokenSafe : NormalResult Unique.withValue 42 := tokenVerified.normal

end Theseus.Applications.Mixed
