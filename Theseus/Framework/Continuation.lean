import Lean

/-! Compose higher-order rules with a continuation named `next`.
A step commits only if its other premises are solved. The local solver
is never applied to the continuation. -/
namespace Theseus.Framework
open Lean Elab Tactic

elab "cpp_continue_with " "(" side:tacticSeq ")" : tactic => do
  let goals ← getGoals
  let mut pending := []
  for g in goals do
    if ← g.isAssigned then continue
    if let .str _ "next" := ← g.getTag then
      pending := g :: pending
    else
      setGoals [g]
      evalTactic (← `(tactic| solve | $side))
  let [next] := pending | throwError "expected one continuation"
  setGoals [next]

syntax "cpp_compose " "[" term,+ "]" " using " "(" tacticSeq ")" : tactic

macro_rules
  | `(tactic| cpp_compose [$rules:term,*] using ($side:tacticSeq)) => do
    let steps ← rules.getElems.mapM fun rule =>
      `(tacticSeq| (apply $rule; cpp_continue_with ($side)))
    `(tactic| focus (first $[| $steps]*))

end Theseus.Framework
