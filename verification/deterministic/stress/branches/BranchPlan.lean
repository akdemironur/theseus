import Theseus.Framework

/-! Replay instructions on the actual reference judgment. The bound in
each comparison is checked against its imported literal. The two exits
get separate continuations, including distinct proofs for the return.
No instruction retains a metavariable, source term or local proof. -/
namespace BranchPlan
open Lean Meta Elab Tactic Theseus.Framework Theseus.Logic

declare_syntax_cat branchNode
syntax ident (num)? : branchNode

private def step (node : TSyntax `branchNode) : TacticM Unit := withRef node do
  let tag := node.raw[0].getId
  let first := ← getMainGoal
  let rest := (← getGoals).drop 1
  setGoals [first]
  match node with
  | `(branchNode| $_:ident $n:num) =>
    match tag with
    | `outer => evalTactic (← `(tactic| apply Source.Body.branch))
    | `nested => evalTactic (← `(tactic| apply Fallthrough.branch))
    | _ => throwError "expected a comparison instruction"
    evalTactic (← `(tactic| (
      focus
        apply Source.Test.lt (y := ($n : Int)) ⟨rfl,rfl,rfl⟩
        · exact Source.Reads.param
        · exact Source.Reads.lit rfl
      all_goals intro path)))
  | `(branchNode| $_:ident) =>
    let t ← match tag with
      | `resume => `(tactic| apply Fallthrough.resume)
      | `scope => `(tactic| apply Fallthrough.scope)
      | `increment => `(tactic| (
          apply Fallthrough.update
          focus
            apply Source.Updates.inc rfl
            cpp_range))
      | `firstIncrement => `(tactic| (
          apply Source.Body.next
          focus
            apply Source.Updates.block
            apply Source.Updates.inc rfl
            cpp_range))
      | `skipNested => `(tactic| apply Fallthrough.update Source.Updates.skip)
      | `skipOuter => `(tactic| apply Source.Body.next Source.Updates.skip)
      | `answer => `(tactic| (
          apply Source.Body.ret Source.Reads.param
          all_goals cpp_range))
      | _ => throwError "invalid branch instruction {tag}"
    evalTactic t
  | _ => throwError "malformed instruction"
  setGoals ((← getGoals) ++ rest)

-- A caller can replay just one instruction after cpp_enter, then solve
-- or inspect the remaining obligations by ordinary source-level tactics.
elab "branch_step " node:branchNode : tactic => step node

elab "branch_plan " link:ident " [" nodes:branchNode,* "]" : tactic => do
  let saved ← saveState
  try
    let first ← getMainGoal
    let rest := (← getGoals).drop 1
    setGoals [first]
    evalTactic (← `(tactic| cpp_enter using $link))
    for node in nodes.getElems do
      if (← getGoals).isEmpty then throwErrorAt node "unused branch instruction"
      step node
    unless (← getGoals).isEmpty do throwError "truncated branch plan"
    setGoals rest
  catch ex =>
    saved.restore
    throw ex

end BranchPlan
