import Lean
import Lean.LabelAttribute
import Theseus.Syntax

/-! One registered theorem application followed by local assumptions.
    The caller supplies a typed source projection, independently of the
    obligation. The probe reads its location, but never uses it for search.
    Registration order breaks ties between equally short residual lists.
    The command emits evidence only. The tactic builds the actual proof. -/
namespace Theseus.Tests.Diagnostics
open Lean Meta Elab

register_label_attr cpp_vc_rule

private structure Result where
  rule : Option Name
  goals : List MVarId
  cause : String

/-- Assumptions may fix hidden data arguments. Revisit earlier obligations
    when this happens, without guessing witnesses for non-propositions. -/
private def discharge (goals : List MVarId) : MetaM (List MVarId) := do
  let mut pending := goals
  for _ in [:goals.length] do
    for g in pending do
      unless ← g.isAssigned do
        if ← g.withContext (isProp (← g.getType)) then
          let _ ← g.assumptionCore
    let next ← pending.filterM fun g => return !(← g.isAssigned)
    if next.length == pending.length then break
    pending := next
  return pending

private def attempt (target : MVarId) (rule : Name) : MetaM (Option Result) := target.withContext do
  let .thmInfo th ← getConstInfo rule | throwError "expected a theorem at {rule}"
  if th.value.hasSorry then throwError "unfinished theorem at {rule}"
  let proof ← mkConstWithFreshMVarLevels rule
  let (args,infos,conclusion) ← forallMetaTelescope (← inferType proof)
  unless ← isDefEq conclusion (← target.getType) do return none
  postprocessAppMVars `cpp_apply_vc target args infos true true
  let pending ← discharge (args.toList.map (·.mvarId!))
  let value ← instantiateMVars (mkAppN proof args)
  if pending.isEmpty && value.hasMVar then
    return some ⟨some rule,[target],"incomplete-search"⟩
  let incomplete ← pending.anyM fun g => do
    let ty ← instantiateMVars (← g.getType)
    return ty.hasMVar || !(← isProp ty)
  target.assign value
  return some ⟨some rule,pending,
    if incomplete then "incomplete-search" else if pending.isEmpty then "none" else "missing-precondition"⟩

private def resolve (root : MVarId) : MetaM Result := do
  let (_,target) ← root.intros
  let base ← saveState
  let mut best : Option (Result × Meta.SavedState) := none
  for rule in ← labelled `cpp_vc_rule do
    base.restore
    let some trial ← attempt target rule | continue
    if trial.goals.isEmpty then return trial
    if best.all (fun (old,_) => trial.goals.length < old.goals.length) then
      best := some (trial,← saveState)
  let some (result,state) := best | do
    base.restore
    return ⟨none,[target],"no-applicable-rule"⟩
  state.restore
  return result

private def report (site : String) (result : Result) : MetaM Json := do
  let first ← match result.goals with
    | [] => pure Json.null
    | g :: _ => g.withContext do
      let ty ← instantiateMVars (← g.getType)
      return toJson (← ppExpr ty).pretty
  let status := if result.goals.isEmpty then "closed" else "open"
  return Json.mkObj [("schema",toJson "theseus.vc-diagnostic/1"),("site",toJson site),
    ("status",toJson status),("obligation",toJson status),("cause",toJson result.cause),
    ("rule",toJson (result.rule.map Name.toString)),("first",first),
    ("residuals",toJson result.goals.length),("extraneous",toJson (result.goals.length-1)),
    ("proof",toJson "probe"),("refutation",toJson false)]

private def locate (node : Lean.Expr) : MetaM String := do
  let ty ← inferType node
  let info ← if ← isDefEq ty (mkConst ``Theseus.Expr) then mkAppM ``Theseus.Expr.info #[node]
    else if ← isDefEq ty (mkConst ``Theseus.Info) then pure node
    else throwError "expected a translated expression or source information"
  let loc ← whnf (← mkAppM ``Theseus.Info.atLoc #[info])
  let some site := getStringValue? loc | throwError "source projection did not reduce"
  if site.isEmpty then throwError "source projection has no location"
  return site

elab "#cpp_probe_vc " node:term:arg " : " t:term : command =>
  Command.liftTermElabM do
    let source ← Term.elabTerm node none
    let claim ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    let site ← locate (← instantiateMVars source)
    let typ ← instantiateMVars claim
    unless (← isProp typ) && !typ.hasExprMVar do throwError "expected a fixed proposition"
    let root ← mkFreshExprMVar typ .syntheticOpaque
    let row ← report site (← resolve root.mvarId!)
    logInfo m!"{row.compress}"

elab "cpp_apply_vc" : tactic => Tactic.liftMetaTactic fun root => do
  let result ← resolve root
  unless result.goals.isEmpty do
    throwTacticEx `cpp_apply_vc result.goals.head! result.cause
  return []

end Theseus.Tests.Diagnostics
