import Theseus.Framework.Invoke

/-! A consumer has no selected library body. Its ordinary public
statement is checked first. The only inputs accepted at installation
are the independent provider modules and public adequacy theorem. -/
namespace Theseus.Framework.Invoke
open Lean Meta Elab Tactic Logic

private def beginClient (fuel : Nat) : TacticM Unit := withMainContext do
  let ty := (← instantiateMVars (← getMainTarget)).headBeta
  let n+1 := fuel | throwError "consumer binder budget exceeded"
  if ty.isForall then
    evalTactic (← `(tactic| intro))
    beginClient n
  else
    let saved ← saveState
    if (← observing? (withoutRecover (evalTactic (← `(tactic| cpp_client))))).isSome then return
    saved.restore
    if let some t ← unfoldDefinition? ty then
      if t.isForall && !t.bindingDomain!.isSort then
        evalTactic (← `(tactic| cpp_client))
        return
      replaceMainGoal [← (← getMainGoal).change t]
      beginClient n
    else evalTactic (← `(tactic| cpp_client))

local elab "cpp_open_client" : tactic => focus (beginClient 32)

private def inspectRoots (name : Ident) (labels : List Ident) (kind : String) :
    Command.CommandElabM Unit := do
  let ns ← getCurrNamespace
  let mut roots := #[]
  for n in labels do
    let key := ns ++ n.getId
    let some decl := (← getEnv).checked.get.find? key
      | throwError "consumer did not export {key}"
    let some val := decl.value? (allowOpaque := true)
      | throwError "consumer produced an unproved declaration {key}"
    if decl.type.hasSorry || val.hasSorry || val.hasMVar then
      throwError "consumer stopped at {key}, unresolved obligation"
    roots := roots.push key.toString
  let row := Json.mkObj [("schema",toJson "theseus.invoke/1"),
    ("root",toJson (ns ++ name.getId).toString),
    ("install",toJson kind),("declarations",toJson roots)]
  logInfo m!"{row.compress}"

syntax "cpp_invoke " ident " consumer " "(" term ", " term ", " term ", " num ")"
  " : " term " => " term : command
open Command in
elab_rules : command
| `(cpp_invoke $name:ident consumer ($h:term, $p:term, $key:term, $fuel:num)
    : $profile:term => $answer:term) => do
  let label (part : Name) := mkIdentFrom name (name.getId ++ part)
  let caller := label `caller
  let linked := label `linked
  let selected := label `selected
  let lookup := label `lookup
  let witness := label `witness
  emit (← `(theorem $caller:ident : $profile := by cpp_open_client))
  emit (← `(def $selected:ident := cpp_select% (definition $p $key)))
  emit (← `(theorem $lookup:ident :
    (Program.funcs $p).find? (·.name == $key) = some (Definition.fn $selected) :=
    Definition.found $selected))
  emit (← `(theorem $linked:ident : Header.Linked $h $p := by
    constructor <;> first | rfl | decide +kernel))
  emit (← `(theorem $witness:ident : OutcomeOf $p (.normal $answer) :=
    Library.Execution.witness $fuel (by decide +kernel)))
  inspectRoots name [caller,selected,lookup,linked,witness] "required"

private def sources (mods : Array Ident) : MetaM (Array Name) := do
  let env ← getEnv
  let mut names := #[]
  for mod in mods do
    let some idx := env.getModuleIdx? mod.getId | throwErrorAt mod "missing provider module"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      if isPrivateName decl.name then continue
      match decl with
      | .thmInfo _ | .defnInfo _ =>
        if names.size ≥ 1024 then throwError "provider set exceeds the inspection budget"
        names := names.push decl.name
      | _ => pure ()
  return names

/-- Reject unresolved arguments. In particular, the client result
cannot be installed by applying a generic implication whose premise
is the result being sought. -/
private def fillOne (names : Array Name) (target : Lean.Expr) : MetaM Lean.Expr := do
  let target ← instantiateMVars target
  if let some (_,left,right) := target.eq? then
    if ← isDefEq left right then return ← mkEqRefl left
  let env ← getEnv
  let mut candidates := #[]
  for name in names do
    let info ← getConstInfo name
    let ty := info.type
    let some cls := ty.getForallBody.getAppFn.constName? | continue
    if ty.getForallBody.getAppFn == target.getAppFn then
      if let some term ← withoutModifyingState (observing? do
        let e ← mkConstWithFreshMVarLevels name
        let (args,_,res) ← forallMetaTelescope (← inferType e)
        unless ← isDefEq target res do failure
        let result ← instantiateMVars (mkAppN e args)
        if result.hasMVar then failure
        pure result) then
        candidates := candidates.push term
    if ty.isForall || !isStructure env cls then continue
    for field in getStructureFields env cls do
      let some term ← withoutModifyingState (observing? do
        let e ← mkProjection (← mkConstWithFreshMVarLevels name) field
        let projected ← inferType e
        unless projected.getAppFn == target.getAppFn && (← isDefEq projected target) do failure
        let result ← instantiateMVars e
        if result.hasMVar then failure
        pure result) | continue
      candidates := candidates.push term
  let #[e] := candidates | throwError "expected one provider for {target}, found {candidates.size}"
  unless ← isDefEq (← inferType e) target do throwError "provider no longer matches"
  return e

elab "cpp_link_contracts " source:term:arg " from " "[" ids:ident,* "]" : tactic =>
    withMainContext do
  let names ← sources ids.getElems
  let e ← Term.elabTerm source none
  let ty ← inferType e
  let ty ← if ty.isForall then pure ty else whnf ty
  let (args,infos,result) ← forallMetaTelescope ty
  unless ← isDefEq result (← getMainTarget) do throwError "changed consumer endpoint {result}"
  let mut selected := #[]
  for arg in args, bi in infos do
    if !bi.isExplicit || (← arg.mvarId!.isAssigned) then continue
    let proof ← fillOne names (← inferType arg)
    arg.mvarId!.assign proof
    selected := selected.push (← ppExpr proof).pretty
  let proof ← instantiateMVars (mkAppN e args)
  if proof.hasMVar then throwError "undetermined interface parameter"
  logInfo m!"{(toJson selected).compress}"
  closeMainGoal `cpp_link_contracts proof

syntax "cpp_install " ident " consumer " "(" term ", " term ")" " : " term
  " from " "[" ident,+ "]" " via " term : command
open Command in
elab_rules : command
| `(cpp_install $name:ident consumer ($p:term, $answer:term) : $pkg:term from [$mods:ident,*]
    via $lower:term) => do
  let label (part : Name) := mkIdentFrom name (name.getId ++ part)
  let caller := label `caller
  let installed := label `installed
  let verified := label `verified
  let safe := label `safe
  let witness := label `witness
  let outcome := label `outcome
  emit (← `(theorem $installed:ident : $pkg := by
    cpp_link_contracts $caller from [$mods:ident,*]))
  emit (← `(theorem $verified:ident : VerifiedMain $p (· = $answer) (fun _ => False) :=
    $lower $installed))
  emit (← `(theorem $safe:ident : NormalResult $p $answer := VerifiedMain.normal $verified))
  emit (← `(theorem $outcome:ident (o : Outcome) : OutcomeOf $p o ↔ o = .normal $answer :=
    ⟨VerifiedMain.only $verified, fun eq => eq.symm ▸ $witness⟩))
  inspectRoots name [installed,verified,safe,outcome] "closed"

end Theseus.Framework.Invoke
