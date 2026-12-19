import Theseus.Framework.VCMode

/-! Extra VC step for a scalar reference whose enclosing statement must
finish before the function suffix can run. Reuse the ordinary source rule.
All generated premises keep their own program path and the current slot. -/
namespace Theseus.Framework.VC
open Lean Meta Elab Tactic

elab_rules : tactic
| `(tactic| cpp_vc_step $[[$_rules,*]]?) => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let c := context (← goal.getTag)
  if target.isAppOf ``Logic.Fits && c.rule == (``Fallthrough.update).toString then
    return ← instrument "bounds" [] (evalTactic (← `(tactic| cpp_range)))
  let_expr Fallthrough _ id _ stmt _ _ _ := target | throwUnsupportedSyntax
  let kind := if (← whnf stmt).isAppOf ``Stmt.branch then "branch" else "body"
  let c := {c with kind, resources := s!"reference slot {← ppExpr id}"}
  goal.setTag (c.tag "fallthrough")
  instrument "nested" [] (evalTactic (← `(tactic| cpp_step))) (some stmt)

end Theseus.Framework.VC
