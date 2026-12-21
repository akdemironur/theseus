import DualClear
import Theseus.Applications.ChainCallerWitness

namespace Theseus.Tests.JointClient
open Applications Library.IntList

theorem exactOrdinary (o : Outcome) : OutcomeOf interleaved o ↔ o = .normal 17 :=
  ⟨verified.only, fun eq => eq.symm ▸ Lists.reachable⟩

theorem exactBoth (o : Outcome) : OutcomeOf interleaved o ↔ o = .normal 17 :=
  ⟨Both.verified.only, fun eq => eq.symm ▸ Lists.reachable⟩

theorem noFallback : ¬ OutcomeOf interleaved (.normal 3) := by
  intro other
  have bad : (3 : Int) = 17 := Outcome.normal.inj ((exactBoth _).mp other)
  contradiction

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
run_meta do
  let env ← Lean.getEnv
  checkPass env [``Lists.reachable] [``Lists.second,``Both.installed,``operations,``JointDestructor.destroy]
    [``interleaved,``Library.Execution.completed]
  checkPass env [``exactOrdinary] [``Both.verified,``JointDestructor.destroy]
    [``verified,``JointDrain.clear,``Nodes.destroy,``Lists.reachable]
  checkPass env [``exactBoth] [``verified,``Nodes.clearPath,``Nodes.destroy,``exactOrdinary]
    [``Both.verified,``JointDrain.clear,``JointDestructor.destroy,``Lists.reachable]

#print axioms Lists.reachable
#print axioms exactOrdinary
#print axioms exactBoth
#print axioms noFallback
end Theseus.Tests.JointClient
