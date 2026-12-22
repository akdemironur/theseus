import SequenceLaws
import OpenContract

/-! Exercise the same open solver on each perturbation, before any
    successful caller, execution witness or installation is imported. -/
namespace InvokeCases.Isolated.RuleControls
open Lean Combined.Native ProjectedScope

set_option maxRecDepth 32768
set_option maxHeartbeats 22000000

theorem checked : forward.requiresPair ab := by
  unfold DerivedPair.Shape.requiresPair
  intro S V W counter life stable zero runtime ops active destroy provision
  -- Thinning must typecheck before solver failures can count.
  run_tac Elab.Tactic.withMainContext do
    let g ← Elab.Tactic.getMainGoal
    for name in [`counter, `ops, `provision, `destroy] do
      let some d := (← getLCtx).findFromUserName? name | throwError "missing {name}"
      discard <| withoutModifyingState (g.clear d.fvarId)
  fail_if_success (clear counter; cpp_client; done)
  fail_if_success (clear ops; cpp_client; done)
  fail_if_success (clear provision; cpp_client; done)
  fail_if_success (clear destroy; cpp_client; done)
  fail_if_success
    have : Owner.Client.Complete Pair.clientAB forward.answer
      (forward.slots + 1) (forward.history ab.b) := by cpp_client
  fail_if_success
    have : Owner.Client.Complete Pair.clientAB forward.answer
      forward.slots (forward.history ab.b).reverse := by cpp_client
  cpp_client

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  for mod in [`tests.framework.invoke.Compose,`Comparison,`CombinedClient,`PairedBinding,`PairedOpenAB,`PairedLink,
      `tests.framework.invoke.ScopeCombined,`tests.framework.invoke.Reach] do
    if env.header.moduleNames.contains mod then throwError "unexpected import {mod}"
  for name in [`InvokeCases.CombinedAB.caller,`Combined.Native.clientAB,`Combined.main,
      `ProjectedScope.provideAB,`Pair.clientBA] do
    if env.contains name then throwError "visible prior declaration {name}"
  let axioms ← collectAxioms ``checked
  unless axioms.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do
    throwError "unexpected assumptions {axioms}"
  logInfo m!"checked open caller and six rejections, axioms {axioms}"

end InvokeCases.Isolated.RuleControls
