import MixOwnerMethod
import Theseus.Framework.Reconstruction

namespace MixOwner
open Theseus Library.Unique Framework.Automatic Campaign
attribute [-cpp_operation] Theseus.Applications.Owning.get
attribute [local cpp_operation] MixOwner.call

theorem replay {V : View} (owners : Spec program V) : Complete program 27 := by
  owner_cost "recipe" =>
    cpp_reconstruct against (Complete program 27)
    | [] 1 => owner_cost "entry" => cpp_automatic_start
    | [0] 3 => owner_cost "search" => repeat' cpp_automatic_step
    | [0,0] 0 => owner_cost "split" => exact direct
    | [0,1] 0 => owner_cost "split" => exact direct
    | [0,2] 0 => owner_cost "split" => exact direct

#print axioms replay
end MixOwner
