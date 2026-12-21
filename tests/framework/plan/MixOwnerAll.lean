import MixOwnerCertificate
import JoinGate
import Theseus.Framework.Normalize
import Theseus.Framework.Reconstruction

namespace MixOwner
open Theseus Library.Unique Framework.Automatic Campaign
attribute [-cpp_operation] Theseus.Applications.Owning.get
attribute [local cpp_operation] MixOwner.call

theorem combined {V : View} (owners : Spec program V) : Complete program 27 := by
  owner_cost "sharing" => cpp_share_terms =>
    owner_cost "recipe" =>
      cpp_reconstruct against (Complete program 27)
      | [] 1 => owner_cost "entry" => cpp_automatic_start
      | [0] 3 => owner_cost "search" => repeat' first | apply GateJoin.gate false | apply GateJoin.gate true | cpp_automatic_step
      | [0,0] 0 => owner_cost "split" => exact checked
      | [0,1] 0 => owner_cost "split" => exact checked
      | [0,2] 0 => owner_cost "split" => exact checked

#print axioms combined
end MixOwner
