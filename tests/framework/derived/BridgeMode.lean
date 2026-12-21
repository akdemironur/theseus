import Theseus.Framework.InvokeClient

/-! An opt-in elaborator for the existing consumer installer. Try a provider
    predicate on a suffix of the demanded arguments. Check conversion under
    the abstract binders before resolving any provider or view. -/
namespace ContractBridge
open Lean Meta Elab

abbrev Head := Name × Nat

def heads (modules : Array Name) : CoreM (Array Head) := do
  let env ← getEnv
  unless modules.size ≤ 24 && modules.toList.Nodup do throwError "invalid module list"
  let mut found := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "missing provider module {m}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      let .thmInfo th := decl | continue
      if isPrivateName th.name || !th.levelParams.isEmpty || !th.type.isApp then continue
      let .const name [] := th.type.getAppFn | continue
      let head := (name,th.type.getAppNumArgs)
      if !found.contains head then
        if found.size ≥ 128 then throwError "predicate budget exceeded"
        found := found.push head
  return found

def alternatives (choices : Array Head) (goal : Expr) : MetaM (Array Expr) := do
  if goal.hasMVar then throwError "unresolved predicate"
  unless goal.isApp && !goal.isAppOf ``Eq && (← isProp goal) do return #[]
  let env ← getEnv
  let ctx ← getLCtx
  let args := goal.getAppArgs
  let mut found := #[]
  for (head,n) in choices do
    if n > args.size then continue
    let alt := mkAppN (mkConst head) (args.extract (args.size-n) args.size)
    let .ok sort := Kernel.check env ctx alt | continue
    if sort == mkSort .zero && Kernel.isDefEqGuarded env ctx goal alt then
      found := found.push alt
  return found

def expose (choices : Array Head) (claim : Expr) : MetaM Expr := do
  if claim.hasMVar then throwError "undetermined caller type"
  let reduced ← if claim.isForall then pure claim else whnf claim
  let hinted ← forallTelescope reduced fun xs result => do
    if xs.size > 32 then throwError "caller binder budget exceeded"
    let mut ty := result
    for x in xs.reverse do
      let localDecl ← x.fvarId!.getDecl
      let input := localDecl.type
      let candidates ← if localDecl.binderInfo.isExplicit then alternatives choices input else pure #[]
      let next ← match candidates with
        | #[] => pure input
        | #[alt] => pure alt
        | _ => throwError "ambiguous definitionally equal heads for {input}"
      if next != input then
        logInfo m!"contract bridge {input.getAppFn} to {next.getAppFn}"
      ty := mkForall localDecl.userName localDecl.binderInfo next (ty.abstract #[x])
    return ty
  let env ← getEnv
  let ctx ← getLCtx
  unless (Kernel.check env ctx hinted).isOk && Kernel.isDefEqGuarded env ctx hinted claim do
    throwError "changed caller telescope"
  return hinted

elab "cpp_bridge% " name:ident " from " "[" mods:ident,* "]" : term => do
  let e ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo name)
  let found ← heads (mods.getElems.map (·.getId))
  let hinted ← expose found (← inferType e)
  mkExpectedTypeHint e hinted

/-- Only a bare, named caller opts in. The parenthesized second form uses
    the standard installer and its ambiguity and argument checks. -/
scoped macro_rules
  | `(tactic| cpp_link_contracts $name:ident from [$mods:ident,*]) =>
    `(tactic| cpp_link_contracts (cpp_bridge% $name from [$mods,*]) from [$mods,*])

end ContractBridge
