import Theseus.Framework.Client
import Lean.LabelAttribute

/-! Resolve client judgments through public theorems. The search knows
    neither the names of the libraries nor the shape of a C++ statement.
    An application has to unify with the full target. Explicit proof
    premises become Lean goals. Data are taken from the local contract. -/
namespace Theseus.Framework.ClientSearch
open Lean Meta Elab Tactic

register_label_attr cpp_client_law

initialize registerTraceClass `Theseus.client.search

/-- Collect expressions written in the types of public premises.
    The target and declaration bodies are never sources of data. -/
private def terms : MetaM (Array Lean.Expr) := do
  let mut out := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let mut queue := decl.type.getAppArgs
    for _ in [:5] do
      let mut more := #[]
      for e in queue do
        if e.hasLooseBVars || e.hasMVar || out.contains e then continue
        if out.size ≥ 256 then throwError "public term budget exceeded"
        out := out.push e
        more := more ++ e.getAppArgs
      queue := more
  return out

private def same (t u : Lean.Expr) : MetaM Bool := do
  if t.getAppFn != u.getAppFn then return false
  withoutModifyingState (isDefEq t u)

/-- Look one field deep. A list contributes its elements in source order.
    Reduction exposes list constructors. Never inspect a proof body. -/
private def choices (target : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let env ← getEnv
  let mut found := #[]
  let xs ← terms
  let mut pool := xs
  for x in xs do
    let ty ← inferType x
    let some c := ty.getAppFn.constName? | continue
    unless isStructure env c do continue
    for field in getStructureFields env c do
      if pool.size ≥ 1024 then throwError "public projection budget exceeded"
      pool := pool.push (← mkProjection x field)
  for x in pool do
    let t ← inferType x
    if ← same t target then found := found.push x
    let_expr List dom := t | continue
    unless ← same dom target do continue
    let mut tail := x
    for i in [:65] do
      let_expr List.cons _ item rest := ← whnf tail | break
      if i == 64 then throwError "public list budget exceeded"
      found := found.push item
      tail := rest
  let result := found.toList.eraseDups.toArray
  if result.size > 64 then throwError "public data budget exceeded"
  return result

private def locals (target : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let mut out := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if target.isForall then
      let .forallE _ domain _ _ := ← whnf decl.type | continue
      if domain.getAppFn != target.bindingDomain!.getAppFn then continue
    else if decl.type.getAppFn != target.getAppFn then continue
    if ← withoutModifyingState (isDefEq decl.type target) then
      out := out.push decl.toExpr
  return out

private def splitFields : TacticM Unit := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let t ← Meta.transform t (pre := fun e => do
    let some c := e.getAppFn.constName? | return .continue
    unless (← getProjectionFnInfo? c).isSome do return .continue
    let some q ← unfoldDefinition? e | return .continue
    let some r ← reduceProj? q | return .continue
    return .visit r)
  replaceMainGoal [← (← getMainGoal).change t]

local elab "cpp_client_projections" : tactic => splitFields

private def side : TacticM Unit := do
  evalTactic (← `(tactic| focus
    first
    | assumption
    | rfl
    | decide +kernel
    | (change _ ∧ _; decide +kernel)
    | (intros; first
       | assumption
       | rfl
       | (constructor <;> (cpp_client_projections; (try simp only [Array.size_replicate]); omega)))))

private def relevant (target : Lean.Expr) : MetaM (Array Name) := do
  let mut names := #[]
  let rules ← labelled `cpp_client_law
  if rules.size > 64 then throwError "public law budget exceeded"
  for name in rules do
    let .thmInfo law ← getConstInfo name | throwError "expected a public theorem at {name}"
    if law.type.getForallBody.getAppFn == target.getAppFn then names := names.push name
  return names

/-- Bind dependencies before comparing the conclusion. Keep implicit
    variables shared between siblings, e.g. a cost and ordered events.
    Search at most one non-singleton data source per application. -/
private def prepare (name : Name) (i : Nat) : TacticM (Nat × Option (Array MVarId)) :=
  withMainContext do
    let goal ← getMainGoal
    let e ← mkConstWithFreshMVarLevels name
    let (args,info,out) ← forallMetaTelescope (← inferType e)
    let mut count := 1
    if args.size > 64 then throwError "public law binder budget exceeded"
    -- A later premise can determine implicit inputs of an earlier one.
    -- Every successful round binds at least one new parameter.
    for _ in [:args.size+1] do
      let mut changed := false
      let mut clash := none
      for a in args, b in info do
        if !b.isExplicit || (← a.mvarId!.isAssigned) then continue
        let t ← instantiateMVars (← inferType a)
        let mut values ← locals t
        if values.size > 1 then
          clash := some t.getAppFn
          continue
        if values.isEmpty && !(← isProp t) && !t.hasMVar then
          values ← choices t
        if values.isEmpty then continue
        let mut ix := 0
        if values.size > 1 then
          if count != 1 then throwError "multiple ambiguous inputs"
          ix := i
          count := values.size
        let some value := values[ix]? | return (count, none)
        unless ← isDefEq (← inferType value) t do return (count, none)
        a.mvarId!.assign value
        changed := true
      if !changed then
        if let some h := clash then throwError "ambiguous premise of {name} at {h}"
        break
    unless ← isDefEq out (← goal.getType) do return (count,none)
    goal.assign (mkAppN e args)
    let mut pending := #[]
    for a in args, b in info do
      if b.isExplicit && !(← a.mvarId!.isAssigned) then
        unless ← isProp (← inferType a) do return (count,none)
        pending := pending.push a.mvarId!
    return (count,some pending)

private def solve (budget : IO.Ref Nat) (depth : Nat) (via : Option Name := none) : TacticM Unit := withMainContext do
  let depth+1 := depth | throwError "client law search depth exhausted"
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let rules ← match via with
    | some rule => pure #[rule]
    | none => relevant ty
  if rules.isEmpty then return ← side
  let mut reason := m!"no conclusion matched"
  for name in rules do
    for i in [:64] do
      let left+1 ← budget.get | throwError "client law search exceeded 256 attempts"
      budget.set left
      let saved ← saveState
      let (count,pending) ← prepare name i
      if let some subgoals := pending then
        try
          withoutRecover do
            for g in subgoals do
              unless ← g.isAssigned do
                setGoals [g]
                solve budget depth
                unless ← g.isAssigned do throwError "open premise of {name}"
            if (← instantiateMVars (mkMVar goal)).hasMVar then
              throwError "unresolved inputs to {name}"
          trace[Theseus.client.search] "proved by {name} using choice {i+1}/{count}"
          setGoals []
          return
        catch ex => reason := m!"{name} left a premise open\n{ex.toMessageData}"
      saved.restore
      trace[Theseus.client.search] "rejected {name} choice {i+1}/{count}"
      if count ≤ i+1 then break
  throwError "could not prove {ty.getAppFn} from public laws\n{reason}"

@[tactic Theseus.Framework.cppClient] private def search : Tactic := fun _ => withMainContext do
  if (← relevant (← getMainTarget)).isEmpty then throwUnsupportedSyntax
  let budget ← IO.mkRef 256
  focus (solve budget 68)

/-- Supply a checked open theorem and named provider facts. Use the same
    unifier and side conditions as open search. Every named fact must
    occur in the assignment to the inner goal. -/
elab "cpp_client" " via " law:ident " from " "[" ids:ident,+ "]" : tactic => focus do
  let name ← realizeGlobalConstNoOverloadWithInfo law
  let .thmInfo entry ← getConstInfo name | throwErrorAt law "expected an open theorem"
  let target ← instantiateMVars (← getMainTarget)
  unless entry.type.getForallBody.getAppFn == target.getAppFn do
    throwErrorAt law "expected a client law concluding {target.getAppFn}"
  let providers := ids.getElems
  if providers.size > 64 then throwError "provider budget exceeded"
  let mut used := #[]
  let mut goal ← getMainGoal
  for id in providers do
    let f ← realizeGlobalConstNoOverloadWithInfo id
    let proof ← mkConstWithFreshMVarLevels f
    let type ← inferType proof
    unless (← isProp type) && !type.hasMVar && type.getForallBody.getAppFn != target.getAppFn do
      throwErrorAt id "expected an independent provider fact"
    let (ref,rest) ← goal.note (← mkFreshUserName `provider) proof
    goal := rest
    used := used.push ref
  setGoals [goal]
  let budget ← IO.mkRef 256
  solve budget 68 (some name)
  let proof ← instantiateMVars (mkMVar goal)
  for ref in used, id in providers do
    unless proof.containsFVar ref do throwErrorAt id "unused provider fact"

end Theseus.Framework.ClientSearch
