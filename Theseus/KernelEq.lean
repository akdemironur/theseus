import Lean.Elab.Tactic.Decide

/-! Reflexivity for open machine terms. Check reduction before closing
the goal so a failed attempt can backtrack. The kernel checks Eq.refl
at the original type, abstracting over all open variables. -/
namespace Theseus
open Lean Meta Elab Tactic

def closeKernelEq (tag : Name) (expected := "expected equality")
    (failure := "not definitionally equal") : TacticM Unit :=
  closeMainGoalUsing tag fun goal _ => do
    let goal ← instantiateMVars goal
    let some (_, lhs, rhs) := goal.eq? | throwError expected
    unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) lhs rhs do
      throwError failure
    withOptions (Elab.async.set · false) <| mkAuxTheorem goal (← mkEqRefl rhs)

namespace CoreLife.Validator

scoped elab "lifetime_eq" : tactic =>
  closeKernelEq `lifetime_eq "expected a local equality" "the local obligation did not reduce"

end CoreLife.Validator
end Theseus
