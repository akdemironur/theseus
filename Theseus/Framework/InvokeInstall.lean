import Theseus.Framework.Invoke

/-! Install a generated operation into an interface in a separate module.
The inspected body worker does not import the other implementations.
Only one linked proof in a declared provider module may close each
remaining field. A provider is never consulted for the selected field. -/
namespace Theseus.Framework.Invoke
open Lean Meta Elab Tactic Logic

private def provider (p link goal : Lean.Expr) (modules : Array Ident) : TacticM Lean.Expr := do
  let env ← getEnv
  let mut found := #[]
  for id in modules do
    let some idx := env.getModuleIdx? id.getId
      | throwErrorAt id "unknown sibling module {id}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.size > 1024 then throwErrorAt id "sibling module exceeds the inspection limit"
    for name in names do
      let some (.thmInfo th) := env.find? name | continue
      if th.type.getForallBody.getAppFn != goal.getAppFn then continue
      for arg in [link,p] do
        let some e ← observing? (mkAppM name #[arg]) | continue
        let e ← instantiateMVars e
        if e.hasMVar || !(← isDefEq (← inferType e) goal) then continue
        found := found.push e
  let #[e] := found | throwError "expected one sibling for {goal}, found {found.size}"
  return e

syntax "cpp_supply " term:arg " in " term:arg " using " term:arg " from "
  "[" ident,+ "]" : tactic
elab_rules : tactic
| `(tactic| cpp_supply $body:term in $p:term using $link:term from [$mods:ident,*]) =>
    withMainContext do
      if mods.getElems.size > 24 then throwError "too many sibling modules"
      let program ← Term.elabTerm p (some (mkConst ``Program))
      let linked ← Term.elabTerm link none
      let selected ← Term.elabTerm (← `($body $link)) none
      let selectedTy := (← inferType selected).headBeta
      let mut used := false
      let mut roots := #[]
      evalTactic (← `(tactic| constructor))
      for g in ← getGoals do
        let goal ← instantiateMVars (← g.getType)
        if ← isDefEq selectedTy goal then
          if used then throwError "selected role occurs more than once"
          g.assign selected
          used := true
        else
          let supplied ← provider program linked goal mods.getElems
          g.assign supplied
          roots := roots.push supplied.getAppFn.constName!.toString
      unless used do throwError "interface excludes selected role {selectedTy}"
      logInfo m!"{(toJson roots).compress}"
      replaceMainGoal []

syntax "cpp_install " ident " (" term ", " term ")" " : " term " from "
  "[" ident,+ "]" (" via " term)? : command
open Command in
elab_rules : command
| `(cpp_install $name:ident ($p:term, $answer:term) : $pkg:term from [$mods:ident,*]
    $[via $lower:term]?) => do
  let label (part : Name) := mkIdentFrom name (name.getId ++ part)
  let caller := label `caller
  let body := label `body
  let linked := label `linked
  let installed := label `installed
  let verified := label `verified
  let safe := label `safe
  let witness := label `witness
  let outcome := label `outcome
  emit (← `(theorem $installed:ident : $pkg := by
    cpp_supply $body in $p using $linked from [$mods:ident,*]))
  let contract ← match lower with
    | some f => `($f $installed)
    | none => `($installed)
  emit (← `(theorem $verified:ident : VerifiedMain $p (· = $answer) (fun _ => False) :=
    $caller $contract))
  emit (← `(theorem $safe:ident : NormalResult $p $answer := VerifiedMain.normal $verified))
  emit (← `(theorem $outcome:ident (o : Outcome) : OutcomeOf $p o ↔ o = .normal $answer :=
    ⟨VerifiedMain.only $verified, fun eq => eq.symm ▸ $witness⟩))
  let ns ← getCurrNamespace
  let mut roots := #[]
  for n in [installed,verified,safe,outcome] do
    let key := ns ++ n.getId
    let some decl := (← getEnv).checked.get.find? key
      | throwError "installation did not export {key}"
    let some val := decl.value? (allowOpaque := true)
      | throwError "installation produced an unproved declaration {key}"
    if decl.type.hasSorry || val.hasSorry || val.hasMVar then
      throwError "installation stopped at {key}, unresolved obligation"
    roots := roots.push key.toString
  let row := Json.mkObj [("schema",toJson "theseus.invoke/1"),("root",toJson (ns ++ name.getId).toString),
    ("install",toJson "closed"),("declarations",toJson roots)]
  logInfo m!"{row.compress}"

end Theseus.Framework.Invoke
