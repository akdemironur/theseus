import Theseus.Framework.Inspect

/-! A script is a preorder traversal of rule applications. Inspecting the
    script checks its shape without elaborating the tactics. Reconstruction
    opens each node on the current target and checks its actual children.
    Only explicit manual leaves can remain after the transaction. -/
namespace Theseus.Framework.VC.Reconstruction
open Lean Meta Elab Tactic

structure Step where
  path : List Nat
  count : Nat
  route : Option String
  action : Option Syntax

declare_syntax_cat cppRecipeStep
syntax "[" num,* "]" num (str)? " => " tacticSeq : cppRecipeStep
syntax "[" num,* "]" (str)? " by_hand" : cppRecipeStep

private def readStep (s : TSyntax `cppRecipeStep) : TacticM Step := do
  match s with
  | `(cppRecipeStep| [$xs:num,*] $n:num $[$label:str]? => $act:tacticSeq) =>
    return ⟨xs.getElems.toList.map (·.getNat),n.getNat,label.map (·.getString),some act.raw⟩
  | `(cppRecipeStep| [$xs:num,*] $[$label:str]? by_hand) =>
    return ⟨xs.getElems.toList.map (·.getNat),0,label.map (·.getString),none⟩
  | _ => throwUnsupportedSyntax

private def readPlan (steps : Array (TSyntax `cppRecipeStep)) : TacticM (Array Step) := do
  unless steps.size ≤ 256 do throwError "reconstruction exceeds 256 nodes"
  let mut todo : List (List Nat) := [[]]
  let mut result := #[]
  for s in steps do
    let p ← readStep s
    let path :: rest := todo | throwErrorAt s "extra reconstruction step"
    unless p.path == path do throwErrorAt s "expected reconstruction path {path}"
    unless result.size + 1 + rest.length + p.count ≤ steps.size do
      throwErrorAt s "truncated reconstruction"
    todo := (List.range p.count).map (path ++ [·]) ++ rest
    result := result.push p
  unless todo.isEmpty do throwError "missing reconstruction root"
  return result

syntax "cpp_recipe?" ("|" cppRecipeStep)* : tactic
syntax "cpp_reconstruct" " against " term:arg ("|" cppRecipeStep)* : tactic

elab_rules : tactic
| `(tactic| cpp_recipe? $[| $steps:cppRecipeStep]*) => do
  let plan ← readPlan steps
  let rows := plan.map fun p => Json.mkObj [
    ("path",toJson p.path), ("children",toJson p.count), ("route",toJson p.route),
    ("manual",toJson p.action.isNone)]
  logInfo m!"{(Json.arr rows).compress}"
| `(tactic| cpp_reconstruct against $expect $[| $steps:cppRecipeStep]*) => do
  let plan ← readPlan steps
  let saved ← Tactic.saveState
  try
    focus do
      withMainContext do
        let goal ← getMainGoal
        let ty ← instantiateMVars (← goal.getType)
        let expected ← instantiateMVars (← Term.elabTermAndSynthesize expect (some (mkSort .zero)))
        if ty.hasMVar || expected.hasMVar || !(← isDefEq ty expected) then
          throwError "stale or unresolved reconstruction target"
        let mut nodes ← Inspect.capture
        let mut pending := #[]
        for p in plan do
          let [n] := nodes.filter (·.id.path == p.path)
            | throwError "missing reconstruction node {p.path}"
          if let some route := p.route then
            let current := (context (← n.goal.getTag)).route
            unless current == route do
              throwError "reconstruction {n.id.render} expected {route}, received {current}"
          let some act := p.action | do
            pending := pending.push n.goal
            continue
          let (next,_,err) ← Inspect.attempt nodes p.path act false
          if let some msg := err then throwErrorAt act "reconstruction {n.id.render} failed\n{msg}"
          unless next.length + 1 == nodes.length + p.count do
            throwErrorAt act "reconstruction {n.id.render} expected {p.count} children"
          nodes := next
        unless nodes.map (·.goal) == pending.toList do throwError "unexpected reconstruction leaves"
        let proof ← instantiateMVars (mkMVar goal)
        if proof.hasSorry || (pending.isEmpty && proof.hasMVar) then
          throwError "incomplete reconstruction"
        check proof
        unless ← isDefEq ty (← inferType proof) do throwError "reconstruction changed the judgment"
        setGoals pending.toList
  catch ex =>
    saved.restore true
    throw ex

end Theseus.Framework.VC.Reconstruction
