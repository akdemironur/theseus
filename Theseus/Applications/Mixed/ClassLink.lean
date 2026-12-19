import Theseus.Applications.Mixed.ClassClients
import Theseus.Applications.Mixed.ClassProviders
import Theseus.Applications.ChainAPI
import Theseus.Applications.Owner
import Theseus.Logic.Normal

namespace Theseus.Applications.Mixed
open Framework.Automatic Library Logic

theorem listVerified : VerifiedMain IntList.withValue (· = 41) (fun _ => False) := by
  have link : Header.Linked IntList.library IntList.withValue := by
    constructor <;> first | rfl | decide
  obtain ⟨storage,start,change,test⟩ := Chains.laws (Nodes.implementation link)
  exact (fromList storage start change test).verified

theorem ownerVerified : VerifiedMain Unique.withValue (· = 42) (fun _ => False) := by
  have link : Header.Linked Unique.library Unique.withValue := by
    constructor <;> first | rfl | decide
  obtain ⟨storage,start,test⟩ := Owner.laws (Applications.Owner.implementation link)
  exact (fromOwner storage start test).verified

theorem listSafe : NormalResult IntList.withValue 41 := listVerified.normal
theorem ownerSafe : NormalResult Unique.withValue 42 := ownerVerified.normal

end Theseus.Applications.Mixed
