import PaidClear

namespace Theseus.Tests.JointClient
open Applications Library.IntList Framework.JointLoop.Model

set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

run_meta do
  let env ← Lean.getEnv
  for m in [`Theseus.Applications.ChainCallerNative, `Theseus.Applications.ChainCallerExact,
      `Theseus.Applications.ChainCallerWitness] do
    if env.header.moduleNames.contains m then throwError "unexpected import {m}"
  let old := [``Nodes.implementation,``Nodes.invoke,``Nodes.clear,
    `Theseus.Applications.Lists.other,`Theseus.Applications.Lists.verifiedOther,
    `Theseus.Applications.Lists.exactOther,`Theseus.Applications.Lists.reachable,
    `Theseus.Library.Execution,`Theseus.Tests.Separate,`Theseus.Tests.JointDrain.inferred]
  let localProof := [``JointDrain.clear,``JointDrain.laws,``JointDrain.exchange,``JointDrain.effect,
    ``JointDrain.leave,``Laws.rule,``Laws.atTest,``Laws.cleanup,``Laws.advance,``Laws.stop,
    ``Prefix.advance,``chargeMove,``chargeStop]
  let client := [``linked,``interleaved,``provide,``operations,``Lists.clear,``Lists.patch,``Spec.invoke]
  let pendingDtor := [``Nodes.destroy,``Nodes.endPath,``Nodes.clearPath]
  checkPass env [``operations] (old ++ pendingDtor)
    (localProof ++ [``Nodes.empty,``Nodes.push,``Nodes.pop,``Nodes.reverse])
  checkPass env [``paid] (old ++ pendingDtor ++ [``Lists.second,``verified])
    (client ++ localProof ++ [``fromCaller,``framed,``endpoint,``inventory,``call])
  checkPass env [``usingDestructor] (old ++ pendingDtor ++ [``paid,``fromCaller])
    (client ++ localProof ++ [``Lists.second])
  checkPass env [``normal] (old ++ [``paid,``fromCaller])
    (client ++ localProof ++ pendingDtor ++ [``Lists.second,``verified,``complete,``usingDestructor])

/-- error: [Theseus.Tests.JointClient.paid] depends on forbidden Theseus.Tests.JointDrain.clear -/
#guard_msgs in
run_meta checkPass (← Lean.getEnv) [``paid] [``JointDrain.clear] []

/-- error: [Theseus.Tests.JointClient.complete] depends on forbidden Theseus.Applications.Nodes.clearPath -/
#guard_msgs in
run_meta checkPass (← Lean.getEnv) [``complete] [``Nodes.clearPath] []

#print axioms Lists.second
#print axioms JointDrain.clear
end Theseus.Tests.JointClient
