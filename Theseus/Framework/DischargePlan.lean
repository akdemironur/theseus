import Theseus.Framework.Reconstruction

/-! Discover and check a small closed reconstruction. The entry produces one
child. The branch tactic determines the ordered frontier, including the empty
frontier. Each remaining goal gets its own occurrence of the same leaf tactic.
Exploration rolls back before the ordinary reconstruction checker runs. -/
namespace Theseus.Framework.VC.Reconstruction
open Lean Elab Tactic

private abbrev Action := TSyntax ``Lean.Parser.Tactic.tacticSeq

private def expandNode (node : Inspect.Node) (act : Action) : TacticM (List Inspect.Node) := do
  let (nodes, _, err) ← Inspect.attempt [node] node.id.path act.raw false
  if let some msg := err then
    throwErrorAt act "discovery {node.id.render} failed\n{msg}"
  return nodes

private def recipeNode (node : Inspect.Node) (count : Nat) (action : Action) :
    TacticM (TSyntax `cppRecipeStep) := do
  let path := node.id.path.toArray.map (Syntax.mkNumLit ∘ toString)
  let n := Syntax.mkNumLit (toString count)
  let tag := Syntax.mkStrLit (context (← node.goal.getTag)).route
  `(cppRecipeStep| [$path:num,*] $n:num $tag:str => $action:tacticSeq)

-- Only the displayed copy loses quotation scopes. Global names captured
-- by a macro might not resolve at its call site, even without a local clash.
private def display {k} (stx : TSyntax k) : TacticM (TSyntax k) := do
  let env ← getEnv
  let clean ← stx.raw.rewriteBottomUpM fun
    | id@(.ident _ _ name refs) => do
      if name.hasMacroScopes then
        let [decl] := refs.filterMap (fun
          | .decl d [] => some d
          | _ => none)
          | return id
        if !decl.hasMacroScopes && env.contains decl then
          unless (← resolveGlobalName name.eraseMacroScopes) == [(decl, [])] do
            return mkIdent (`_root_ ++ decl)
      return id
    | node => pure node
  return ⟨clean.eraseQuoteMacroScopes⟩

private def formatPlan (expect : Term) (steps : Array (TSyntax `cppRecipeStep)) : TacticM String := do
  let mut lines := #["cpp_reconstruct against " ++ (← PrettyPrinter.ppTerm (← display expect)).pretty 1024]
  for step in steps do
    let `(cppRecipeStep| [$path:num,*] $n:num $route:str => $act:tacticSeq) := step
      | throwUnsupportedSyntax
    let path := path.getElems.toList.map (·.getNat)
    let action ← PrettyPrinter.ppTactic (← display (← `(tactic| ($act:tacticSeq))))
    lines := lines.push s!"| {path} {n.getNat} {repr route.getString} => {action.pretty 1024}"
  return String.intercalate "\n" lines.toList

private def discover (preview : Bool) (expect : Term) (entry branch leaf : Action) :
    TacticM (TSyntax `tactic × Option String) := do
  let saved ← Tactic.saveState
  try
    withSuppressedMessages <| focus do
      -- Use the checker's target guard before running any supplied tactic.
      evalTactic (← `(tactic| cpp_reconstruct against $expect | [] by_hand))
      let [root] ← Inspect.capture | throwError "expected one discovery root"
      let [child] ← expandNode root entry
        | throwErrorAt entry "discharge entry must produce one child"
      let children ← expandNode child branch
      let count := children.length
      unless count ≤ 254 do throwErrorAt branch "reconstruction exceeds 256 nodes"
      let mut steps := #[← recipeNode root 1 entry, ← recipeNode child count branch]
      for n in children, i in [0:count] do
        let route := (context (← n.goal.getTag)).route
        let msg := Syntax.mkStrLit s!"leaf {i+1}/{count} at {n.id.path}, route {repr route}"
        let guarded ← `(tacticSeq| first | ($leaf:tacticSeq); done | fail $msg:str)
        steps := steps.push (← recipeNode n 0 guarded)
      let script ← `(tactic| cpp_reconstruct against $expect $[| $steps:cppRecipeStep]*)
      let text ← if preview then some <$> formatPlan expect steps else pure none
      return (script, text)
  finally
    saved.restore true

private def discharge (preview : Bool) (expect : Term) (entry branch leaf : Action) :
    TacticM Unit := do
  let (script, text) ← discover preview expect entry branch leaf
  withoutRecover <| evalTactic script
  if let some t := text then logInfo m!"{t}"

syntax "cpp_discharge" " against " term:arg "|" tacticSeq "|" tacticSeq "|" tacticSeq : tactic
syntax "cpp_discharge?" " against " term:arg "|" tacticSeq "|" tacticSeq "|" tacticSeq : tactic

elab_rules : tactic
| `(tactic| cpp_discharge against $e | $a:tacticSeq | $b:tacticSeq | $c:tacticSeq) =>
  discharge false e a b c
| `(tactic| cpp_discharge? against $e | $a:tacticSeq | $b:tacticSeq | $c:tacticSeq) =>
  discharge true e a b c

end Theseus.Framework.VC.Reconstruction
