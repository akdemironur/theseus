import MixOwnerMethod
import JoinOwnerCompare

namespace MixOwner
open Theseus Library.Unique Framework.Automatic Campaign
attribute [-cpp_operation] Theseus.Applications.Owning.get
attribute [local cpp_operation] MixOwner.call

theorem named {V : View} (owners : Spec program V) : Complete program 27 := by
  owner_cost "entry" => cpp_automatic_start
  owner_cost "search" => repeat' first | apply GateJoin.namedGate false | apply GateJoin.namedGate true | cpp_automatic_step
  all_goals owner_cost "split" => exact direct

#print axioms named
end MixOwner
