import tests.framework.JointDrain
import Theseus.Applications.ChainCallerSample
import Theseus.Applications.ChainAPI
import Theseus.Logic.Normal

/-! Provide the public list operations to the existing open interleaved
    caller. Keep destructor dispatch independent of the ordinary clear call. -/
namespace Theseus.Tests.JointClient
open Logic Library.IntList Framework.Automatic Applications

theorem linked : Header.Linked library interleaved := by
  constructor <;> first | rfl | decide +kernel

theorem operations {p : Program} (link : Header.Linked library p) : Invoke p concrete := by
  intro op
  cases op with
  | empty => exact Nodes.empty link
  | push x => exact Nodes.push link x
  | pop a g old => exact Nodes.pop link a g old
  | reverse => exact Nodes.reverse link
  | clear => exact JointDrain.clear link

theorem provide {p : Program} (link : Header.Linked library p) (finish : Destroy p concrete) :
    Spec p concrete :=
  ⟨Nodes.construct link,operations link,finish⟩

theorem usingDestructor (finish : Destroy interleaved concrete) : Complete interleaved 17 :=
  Lists.second (provide linked finish)

theorem complete : Complete interleaved 17 :=
  usingDestructor (Nodes.destroy linked)

theorem verified : VerifiedMain interleaved (· = 17) (fun _ => False) := complete.verified

theorem normal : NormalResult interleaved 17 := verified.normal

#print axioms linked
#print axioms operations
#print axioms provide
#print axioms usingDestructor
#print axioms complete
#print axioms verified
#print axioms normal
end Theseus.Tests.JointClient
