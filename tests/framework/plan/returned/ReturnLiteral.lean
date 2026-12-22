import GuardedPlan

namespace Campaign
open Theseus Library.Unique Framework.Automatic
attribute [-cpp_operation] Theseus.Applications.Owning.get Theseus.Applications.Owning.read
attribute [local cpp_operation] MixOwner.call MixOwner.guarded

set_option maxHeartbeats 18000000 in
theorem literal {V : View} (owners : Spec program V) : Complete program 27 := by
  cpp_observe_move against (Complete program 27)

#print axioms literal
end Campaign
