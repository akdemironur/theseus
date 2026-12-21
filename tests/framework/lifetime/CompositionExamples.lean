import CompositionMode
import Theseus.Library.Recovery.Child
import Theseus.Library.Recovery.Body

namespace Composition
open Theseus Framework Framework.LifetimeComposition
open scoped CoreLife.Validator
set_option maxHeartbeats 350000

theorem failedChild : Certified Library.Recovery.child
    ⟨["Reset"],["Refuse","Batch"],40,42⟩ 2 [⟨5,0⟩] := by
  compose_recovery

theorem failedBody : Certified Library.Recovery.body
    ⟨["Inner","Outer"],["NestedPair"],31,24⟩ 7 [] := by
  compose_recovery

#print axioms failedChild
#print axioms failedBody

end Composition
