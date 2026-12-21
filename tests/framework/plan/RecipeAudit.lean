import tests.framework.plan.RecipeSpatial
import tests.framework.plan.ExtractionCalls
import tests.framework.plan.RecipeScan
import tests.framework.plan.RecipeDrain
import tests.framework.AuditParts

namespace Theseus.Tests
open Lean Framework Logic Logic.Indexed Library Extraction

#print axioms Planned.prefixStore
#print axioms Planned.pointeeStore
#print axioms Planned.restoreRange
#print axioms Planned.lendRange
#print axioms JointSearch.plannedInvoke
#print axioms JointDrain.plannedTraversal
#print axioms JointDrain.plannedClear
#print axioms RecipeControls.transaction
#print axioms RecipeControls.adjacent
#print axioms RecipeControls.preview
#print axioms RecipeControls.emptyOutline

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let pairs := [
    (``Planned.prefixStore,``Eager.prefixStore),
    (``Planned.pointeeStore,``Eager.pointeeStore),
    (``Planned.restoreRange,``Eager.restoreRange),
    (``Planned.lendRange,``Eager.lendRange),
    (``JointSearch.plannedInvoke,``JointSearch.invoke),
    (``JointDrain.plannedTraversal,``JointDrain.traversal),
    (``JointDrain.plannedClear,``JointDrain.clear)]
  for (current, control) in pairs do
    let .thmInfo a ← getConstInfo current | throwError "expected theorem {current}"
    let .thmInfo b ← getConstInfo control | throwError "expected theorem {control}"
    unless Kernel.isDefEqGuarded env {} a.type b.type do
      throwError "different target {current} / {control}"
  let blocked := pairs.map Prod.snd ++ [`Theseus.Framework.VC.Reconstruction,`Theseus.Framework.VC.Inspect,
    `Theseus.Applications.Spatial,`Theseus.Tests.Extraction.Routes,``Extraction.direct,``Extraction.checked,``Applications.Seek.Operations.traverse,
    `Theseus.Applications.Seek.implementationAt,`Theseus.Applications.Seek.genericAt,
    `Theseus.Applications.Nodes.clear,`Theseus.Applications.Nodes.clearPath,`WhileSearch,`WhileDrain]
  let write := [``ResourceLaw.applyStore,``Take.focus,``Take.right,``putBack,``Take.restore]
  checkPass env [``Planned.prefixStore] blocked (``slice.focus :: write)
  checkPass env [``Planned.pointeeStore] blocked (``Unique.asset.borrow :: write)
  checkPass env [``Planned.restoreRange] blocked [``slice.join,``Take.pair]
  checkPass env [``Planned.lendRange] blocked [``slice.split,``Take.left]
  let common := [``JointLoop.Model.Laws.advance,``JointLoop.Model.Laws.stop]
  checkPass env [``JointSearch.plannedInvoke] blocked
    ([``JointSearch.laws,``JointSearch.start,``JointSearch.leave,``JointLoop.Model.Laws.rule] ++ common)
  checkPass env [``JointDrain.plannedClear] blocked
    ([``JointDrain.enter,``JointDrain.leave,``JointDrain.laws,``JointDrain.effect,``JointLoop.Model.Laws.rule] ++ common)
  checkPass env [``JointDrain.plannedTraversal] blocked
    ([``JointDrain.laws,``JointDrain.exhausted,``JointLoop.Model.Laws.traversal] ++ common)
  checkParts env [`tests.framework.plan.RecipeSpatial,`tests.framework.plan.RecipeScan,
    `tests.framework.plan.RecipeDrain] blocked (pairs.map Prod.fst)
  checkModules env [`Theseus.Framework.Reconstruction,`tests.framework.plan.RecipeControls] []
    [``VC.Inspect.attempt,``RecipeControls.transaction,``RecipeControls.adjacent,
     ``RecipeControls.preview,``RecipeControls.emptyOutline]

end Theseus.Tests
