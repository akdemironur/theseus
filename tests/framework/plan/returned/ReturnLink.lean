import ReturnOpen
import Theseus.Applications.Owner
import Theseus.Logic.Normal

namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Unique Theseus.Framework.Automatic

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem implementation : Spec program Applications.Owner.representation :=
  Applications.Owner.implementation header

theorem linked : Complete program 42 := caller implementation
theorem verified : VerifiedMain program (· = 42) (fun _ => False) := linked.verified
theorem safe : NormalResult program 42 := verified.normal

#print axioms linked
#print axioms verified
#print axioms safe
end Campaign
