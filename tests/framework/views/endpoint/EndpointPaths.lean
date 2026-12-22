import EndpointAudit
import EndpointWitness

/-! Compare the public postcondition and the independent path only after
    checking their separate dependencies. Keep the lexical cut explicit. -/
namespace Theseus.Tests.QueueEndpoint.Sample
open Framework Library Library.Queue

def Exact (p : Program) : Prop := CheckedScript p ∧ ∀ o,
  Reaches p .all (startAt p Wrapped.view) (.final o) ↔ o = .normal 9

theorem exactA : Exact Queue.clientA := by
  refine ⟨runA,fun _ => ⟨onlyNine clientA,?_⟩⟩
  rintro rfl
  exact pathA

theorem exactB : Exact Queue.clientB := by
  refine ⟨runB,fun _ => ⟨onlyNine clientB,?_⟩⟩
  rintro rfl
  exact pathB

#print axioms exactA
#print axioms exactB

set_option maxHeartbeats 18000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let provider := [``Queue.implementation,``RefineQueue.linked,``useQueue,``linked,``clientA,``clientB]
  let proof := [``atCut,``onlyNine,``observed,``checked,``close,``issue,``Logic.wp_walk]
  let witness := [``Theseus.run,``run_sound,``path]
  let blocked := [``initial_sound,``initial,``Sample.rejected,``Sample.observations]
  checkPass env [``onlyNine] (witness ++ provider ++ blocked ++ [``Wrapped.view]) proof
  for (root,wp,exec,op,link,other) in [
      (``exactA,``runA,``pathA,``clientA,``Queue.linkA,``Queue.clientB),
      (``exactB,``runB,``pathB,``clientB,``Queue.linkB,``Queue.clientA)] do
    checkPass env [wp] (witness ++ other :: blocked) [op,link,``useQueue,``observed,``prepare]
    checkPass env [exec] (provider ++ proof ++ other :: blocked)
      (witness ++ [``startAt,``runCode,``exitCode])
    checkPass env [root] (other :: blocked) (witness ++ proof ++ [wp,exec,link,op,``useQueue])

end Theseus.Tests.QueueEndpoint.Sample
