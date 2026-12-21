import Destructor
import Interleaved
import tests.framework.KernelDeps

/-! Both calls to clear now use the joint traversal, including cleanup
    of nonempty lists on the early return. No execution witness here. -/
namespace Theseus.Tests.JointClient.Both
open Applications Logic Library.IntList Framework.Automatic

theorem installed {p : Program} (link : Header.Linked library p) : Spec p concrete :=
  provide link (JointDestructor.destroy link)

theorem complete : Complete interleaved 17 :=
  Lists.second (installed linked)

theorem verified : VerifiedMain interleaved (· = 17) (fun _ => False) :=
  complete.verified

theorem normal : NormalResult interleaved 17 := verified.normal

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

run_meta do
  let env ← Lean.getEnv
  for name in [`Theseus.Applications.ChainCallerNative,`Theseus.Applications.ChainCallerWitness,
      `Theseus.Applications.ChainCallerExact,`OpenClear,`PaidClear] do
    if env.header.moduleNames.contains name then throwError "unexpected proof {name}"
  let old := [``Nodes.implementation,``Nodes.invoke,``Nodes.clear,``Nodes.destroy,``Nodes.clearPath,
    ``Nodes.endPath,``JointClient.complete,``JointClient.verified,``JointClient.usingDestructor,
    `Theseus.Applications.Lists.other,`Theseus.Applications.Lists.reachable,`Theseus.Library.Execution]
  let joint := [``provide,``operations,``JointDrain.clear,``JointDrain.effect,``JointDrain.exchange,
    ``JointDestructor.destroy,``JointDestructor.finish,``JointDestructor.nested,``JointDestructor.walk,
    ``JointDestructor.acquire,``JointDestructor.release,``JointDestructor.retireEmpty]
  checkPass env [``installed] (``Lists.second :: old) joint
  checkPass env [``normal] old (joint ++ [``linked,``interleaved,``installed,``complete,``verified,
    ``Lists.second,``Lists.clear,``Lists.patch,``Lists.provider,``Spec.destroy,``Spec.invoke])

/-- error: [Theseus.Tests.JointClient.Both.verified] depends on forbidden Theseus.Tests.JointDestructor.walk -/
#guard_msgs in
run_meta checkPass (← Lean.getEnv) [``verified] [``JointDestructor.walk] []

#print axioms installed
#print axioms complete
#print axioms verified
#print axioms normal
end Theseus.Tests.JointClient.Both
