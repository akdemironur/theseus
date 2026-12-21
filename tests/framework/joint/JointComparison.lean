import InterleavedAudit
import DestructorAudit
import JointResults
import Theseus.Applications.ChainCallerExact

/-! Compare the installed proofs only after both derivations and their
    witnesses have been checked. Each new proof must stand on its own. -/
namespace Theseus.Tests.JointClient
open Lean Applications

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

run_meta do
  let env ← getEnv
  let old := [``Lists.other,``Lists.verifiedOther,``Lists.safeOther,``Lists.exactOther]
  let ordinary := [``complete,``verified,``normal,``exactOrdinary]
  let both := [``Both.complete,``Both.verified,``Both.normal,``exactBoth]
  for (a,b) in ordinary.zip old ++ both.zip old do
    unless Kernel.isDefEqGuarded env {} (← getConstInfo a).type (← getConstInfo b).type do
      throwError "different interleaved result {a}, {b}"
  let avoid := [``Nodes.implementation,``Nodes.invoke,``Nodes.clear] ++ old
  checkPass env [``exactOrdinary] (avoid ++ both)
    [``complete,``verified,``JointDrain.clear,``Nodes.destroy,``Lists.second,``Lists.reachable]
  checkPass env [``exactBoth] (avoid ++ ordinary ++ [``Nodes.destroy,``Nodes.clearPath])
    [``Both.complete,``Both.verified,``JointDrain.clear,``JointDestructor.destroy,
     ``Lists.second,``Lists.reachable]

#print axioms exactOrdinary
#print axioms exactBoth
end Theseus.Tests.JointClient
