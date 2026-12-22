import EndpointLinked
import EndpointExit
import tests.framework.KernelDeps

/-! Separate the use of the public interface, its implementation, the
constructed caller and the negative controls in the kernel dependencies. -/
noncomputable section
namespace Theseus.Tests.QueueEndpoint
open Framework Library Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

namespace Sample
/-- An independently prepared machine fragment using the linked operations.
The setup and the inner code are separated at the lexical scope entry.
This does not assert that the imported program's main has this code. -/
def CheckedScript (p : Program) : Prop :=
  Exec p (.seq [names.array 4,reference]) site.before (parent localScope) ∧
  (parent localScope).enter = localScope.before ∧
  ∀ γ : GName, iprop(world γ site.before ⊢
    wp p (.live (runCode p Wrapped.view exitCode) [] localScope.before) [] desired)

theorem runA : CheckedScript Queue.clientA := ⟨prepare,rfl,fun _ => observed clientA⟩
theorem runB : CheckedScript Queue.clientB := ⟨prepare,rfl,fun _ => observed clientB⟩

end Sample

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let controls := [``overlap,``onePast,``sameBlock,``Sample.rejected,``Sample.observations]
  let forbidden := [``Queue.implementation,``Queue.concrete,``Wrapped.view,
    `Theseus.Tests.RefineQueue,``Queue.clientA,``Queue.clientB]
  checkPass env [``useQueue] (controls ++ forbidden ++ [`Theseus.Tests.QueueEndpoint.Sample])
    [``Queue.Spec.construct,``Queue.Spec.destroy,``Queue.Trace.run,
      ``Queue.Spec.push,``Queue.Spec.pop,``Queue.Spec.size,``Indexed.eval_read,
      ``schedule,``finish,``effects,``slice.split,``slice.join,``heap.transport]
  checkPass env [``Sample.observed] (controls ++ forbidden ++ [``useQueue])
    [``Sample.checked,``Sample.issue,``Sample.close,``Sample.survives,``Sample.inputs,
      ``Automatic.Site.zeroIssue,``slice.lookup,``Queue.Client.evalOutput,
      ``Reverse.Client.cleanup,``retire_array,``Arguments.mainReturn]
  for (root,link,other) in [(``Sample.runA,``Queue.linkA,``Queue.linkB),
      (``Sample.runB,``Queue.linkB,``Queue.linkA)] do
    checkPass env [root] (other :: controls)
      [link,``linked,``useQueue,``Queue.implementation,``RefineQueue.linked,
       ``RefineQueue.popRule,``RefineQueue.cleanupRule,
       ``Refinement.Operation.Checked.synthesize,``Refinement.Operation.Checked.escape,
       ``Sample.prepare,``eval_subscript,``Sample.observed]
  checkPass env [``overlap] [``useQueue,``RefineQueue.linked] [``slice.focus,``Indexed.exclusive]
  checkPass env [``sameBlock] [``useQueue,``RefineQueue.linked] [``overlap,``Indexed.agreement]
  checkPass env [``onePast] [``useQueue,``RefineQueue.linked] [``Indexed.agreement]

#print axioms useQueue
#print axioms Sample.runA
#print axioms Sample.runB
#print axioms sameBlock
#print axioms onePast
#print axioms Sample.rejected
end Theseus.Tests.QueueEndpoint
