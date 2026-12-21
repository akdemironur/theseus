import MixOwnerCertificate

namespace MixOwner
open Theseus Library.Unique Framework.Automatic Campaign
attribute [-cpp_operation] Theseus.Applications.Owning.get
attribute [local cpp_operation] MixOwner.call

theorem structural {V : View} (owners : Spec program V) : Complete program 27 := by
  owner_cost "entry" => cpp_automatic_start
  owner_cost "search" => repeat' cpp_automatic_step
  all_goals owner_cost "split" => exact checked

#print axioms structural
end MixOwner
