import Theseus.Framework.AuxiliaryMode

/-! Goal-directed helper discovery for closed binary inductives. Recover a
repeated composite continuation from an equality and abstract changing
parameters before induction. All generated proofs stay local to the goal. -/
namespace Theseus.Framework.Auxiliary.Binary
open Lean Meta Elab Tactic

private structure Recipe where
  base : Name
  node : Name
  recursor : Name
  equation : Name
  major : Nat
  seed : Nat
  shared : List Nat
  deriving Repr

/-- Collect distinct fully applied subterms in outermost-first order.
A nested call must be specialized before its argument changes. -/
private def calls (e : Term) (name : Name) (arity : Nat) : MetaM (Array (Array Term)) := do
  let results ← IO.mkRef #[]
  e.forEach fun t => do
    if t.isAppOfArity name arity then results.modify (·.push t.getAppArgs)
  return ← results.get

/-- Require two different immediate recursive children in the exposed
equation. A seed may change on just one call, as in threaded traversal. -/
private def expose (lhs rhs : Term) : MetaM (Array Recipe) := do
  let some name := lhs.getAppFn.constName? | return #[]
  unless rhs.isAppOfArity ``HAppend.hAppend 6 do return #[]
  let some equations ← getEqnsFor? name | return #[]
  let args := lhs.getAppArgs
  let mut result := #[]
  for i in [:args.size] do
    unless args[i]!.isFVar do continue
    let ty ← whnf (← inferType args[i]!)
    let .const family [] := ty | continue
    let .inductInfo ind ← getConstInfo family | continue
    let [base,node] := ind.ctors | continue
    unless ind.numParams == 0 && ind.numIndices == 0 && ind.all.length == 1 do continue
    unless ← isDefEq (← inferType (mkConst base)) ty do continue
    unless ← isDefEq (← inferType (mkConst node)) (← mkArrow ty (← mkArrow ty ty)) do continue
    for eqn in equations do
      let more ← forallTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels eqn)) fun _ t => do
        let some (_,l,r) := t.eq? | return #[]
        unless l.isAppOfArity name args.size do return #[]
        let fn := l.getAppArgs
        unless fn[i]!.isAppOfArity node 2 do return #[]
        let kids := fn[i]!.getAppArgs
        unless kids.all (·.isFVar) && kids[0]! != kids[1]! do return #[]
        let subs ← calls r name args.size
        unless subs.size == 2 && kids.all (fun c => subs.any fun a => a[i]! == c) do return #[]
        let mut shapes := #[]
        for j in [:args.size] do
          let seed := args[j]!
          unless seed.isApp && !seed.isAppOf ``List.nil && (← whnf (← inferType seed)).isAppOf ``List do continue
          let a := rhs.appFn!.appArg!
          let b := rhs.appArg!
          unless a == seed || b == seed do continue
          let other := if a == seed then b else a
          unless other.isAppOfArity name args.size && other.getAppArgs[j]!.isAppOf ``List.nil do continue
          unless args.set! j other.getAppArgs[j]! == other.getAppArgs do continue
          unless fn[j]!.isFVar && subs.any (fun xs => xs[j]! != fn[j]!) do continue
          let mut changed := []
          let mut stable := []
          for k in [:args.size] do
            if k == i || k == j || !args[k]!.isFVar then continue
            if (← isType args[k]!) || (← isProof args[k]!) then continue
            if subs.any (fun xs => xs[k]! != fn[k]!) then changed := changed ++ [k]
            else stable := stable ++ [k]
          shapes := shapes.push (Recipe.mk base node (mkRecName family) eqn i j (changed ++ stable))
        return shapes
      result := result ++ more
  return result

/-- Expose each side once. Do not feed a generic IH to the normalizer.
Specialize only at strict children with nonempty continuations. -/
private def branch (recipe : Recipe) (l r il ir target : Term) (limit : Nat) :
    MetaM Attempt := do
  let some (_,lhs,_) := target.eq? | return .residual "expected equality" []
  let head := lhs.getAppFn.constName!
  let hole ← mkFreshExprMVar target .syntheticOpaque
  let mut g := hole.mvarId!
  let mut trace := []
  for _ in [:2] do
    if trace.length ≥ limit then return .residual "rewrite limit" trace
    let step ← g.rewrite (← g.getType) (← mkConstWithFreshMVarLevels recipe.equation)
      false {occs := .pos [1], transparency := .reducible}
    unless step.mvarIds.isEmpty do return .residual "constructor premises" trace
    g ← g.replaceTargetEq step.eNew step.eqProof
    trace := trace ++ [recipe.equation]
  let expanded ← instantiateMVars (← g.getType)
  let indices := (recipe.shared ++ [recipe.seed]).toArray
  let mut localRules := []
  for args in ← calls expanded head lhs.getAppNumArgs do
    if args[recipe.seed]!.isAppOf ``List.nil then continue
    let child := args[recipe.major]!
    unless child == l || child == r do return .residual "non-child call" trace
    let ih := if child == l then il else ir
    let label := if child == l then `leftIH else `rightIH
    let specialized := mkAppN ih (indices.map fun i => args[i]!)
    localRules := localRules ++ [Rule.mk label specialized]
  match ← normalize expanded (localRules ++ (← rulesFor publicRules)) (limit - 2) with
  | .residual message used => return .residual message (trace ++ used)
  | .success solution =>
    unless solution.used.contains `leftIH && solution.used.contains `rightIH do
      return .residual "two-child induction unnecessary" (trace ++ solution.used)
    g.assign solution.proof
    return .success ⟨← instantiateMVars hole,trace ++ solution.used⟩

private def prove (recipe : Recipe) (ty motive : Term) (limit : Nat) : MetaM Attempt := do
  let base := (mkApp motive (mkConst recipe.base)).headBeta
  let zero ← forallTelescope base fun vars conclusion => do
    match ← normalize conclusion (← rulesFor publicRules) limit with
    | .success r => return Attempt.success ⟨← mkLambdaFVars vars r.proof,r.used⟩
    | residual => return residual
  let .success z := zero | return zero
  withLocalDeclD `left ty fun l =>
  withLocalDeclD `right ty fun r =>
  withLocalDeclD `leftIH (mkApp motive l).headBeta fun il =>
  withLocalDeclD `rightIH (mkApp motive r).headBeta fun ir => do
    let step := (mkApp motive (mkApp2 (mkConst recipe.node) l r)).headBeta
    forallTelescope step fun vars conclusion => do
      match ← branch recipe l r il ir conclusion limit with
      | .residual msg trace => return .residual msg trace
      | .success sol =>
        let pf ← mkLambdaFVars (#[l,r,il,ir] ++ vars) sol.proof
        let recursor := mkApp3 (mkConst recipe.recursor [.zero]) motive z.proof pf
        return .success ⟨recursor,z.used ++ [recipe.node] ++ sol.used⟩

private def trial (target lhs : Term) (recipe : Recipe) (limit : Nat) :
    MetaM (Except String Discovery) := do
  try
    let args := lhs.getAppArgs
    let picks := (recipe.major :: recipe.shared ++ [recipe.seed]).toArray
    let original := picks.map fun i => args[i]!
    let types ← original.mapM inferType
    let params := types.mapIdx (fun i t => (Name.mkSimple s!"x{i}",fun _ => pure t))
    withLocalDeclsD params fun fresh => do
      let generalized := target.replace fun t =>
        if let some i := original.idxOf? t then fresh[i]? else none
      let body ← mkForallFVars (fresh.extract 1 fresh.size) generalized
      let motive ← mkLambdaFVars #[fresh[0]!] body
      let conjecture ← mkForallFVars #[fresh[0]!] body
      Meta.check conjecture
      match ← prove recipe types[0]! motive limit with
      | .residual reason steps => return .error s!"{reason} after {steps}"
      | .success sol =>
        let pf ← instantiateMVars sol.proof
        if pf.hasMVar || pf.hasSorry then return .error "incomplete helper"
        Meta.check pf
        unless ← isDefEq (← inferType pf) conjecture do return .error "helper changed"
        return .ok ⟨⟨mkAppN pf original,sol.used⟩,conjecture⟩
  catch ex =>
    if ex.isInterrupt || ex.isMaxHeartbeat || ex.isMaxRecDepth then throw ex
    return .error (← ex.toMessageData.toString)

private def install (goal : MVarId) (pf : Term) (parents : List Term) : TacticM Unit := do
  let mut result := pf
  for parent in parents do result ← mkAppM ``congrArg #[parent,result]
  result ← instantiateMVars result
  if result.hasMVar || result.hasSorry then throwError "unresolved binary helper"
  Meta.check result
  unless ← isDefEq (← goal.getType) (← inferType result) do throwError "parent changed"
  for n in result.getUsedConstants do
    for ax in ← collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unsupported axiom {ax} through {n}"
  goal.assign result
  replaceMainGoal []

private def search (bounds : Bounds) (selected : Option Nat) : TacticM Unit := withMainContext do
  let begin ← IO.getNumHeartbeats
  let budget := do
    if (← IO.getNumHeartbeats) - begin > 2_000_000 * 1000 then
      throwError "binary auxiliary heartbeat limit, result unknown"
  unless bounds.conjectures ≤ 24 && bounds.rewrites ≤ 64 do
    throwError "binary auxiliary policy exceeds 24 conjectures or 64 rewrites"
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if target.hasMVar then throwError "unresolved binary auxiliary query"
  let some (_,left,right) := target.eq? | throwError "expected a model equality"
  let mut lhs := left
  let mut rhs := right
  let mut parents := []
  let mut remaining := bounds.rewrites
  for d in [:bounds.depth+1] do
    if selected.isNone then
      match ← normalize (← mkEq lhs rhs) (← rulesFor publicRules) remaining with
      | .success sol =>
        install goal sol.proof parents
        budget
        logInfo m!"binary public reuse {sol.used}, congruence={d}"
        return
      | .residual reason used =>
        remaining := remaining - used.length
        budget
        if reason == "rewrite limit" || reason == "rewrite cycle" then
          throwError "binary public lookup {reason}, equality remains"
    unless d < bounds.depth && lhs.isApp && rhs.isApp && lhs.appFn! == rhs.appFn! do break
    unless ← isDefEq (← inferType lhs.appArg!) (← inferType rhs.appArg!) do break
    parents := lhs.appFn! :: parents
    lhs := lhs.appArg!
    rhs := rhs.appArg!
  let shapes ← expose lhs rhs
  budget
  if shapes.isEmpty then throwError "no supported binary recursion and repeated seed"
  let mut plans := #[]
  for d in [:bounds.depth+1] do
    for shape in shapes do
      if shape.shared.length ≥ d && plans.size ≤ defaultBounds.conjectures then
        plans := plans.push {shape with shared := shape.shared.take d}
  if let some index := selected then
    if index ≥ min bounds.conjectures plans.size then
      throwError "binary replay absent candidate {index}"
  let mut discarded := #[]
  let mut unused := #[]
  let mut winner := none
  let query ← mkEq lhs rhs
  for plan in plans.take bounds.conjectures, i in [:plans.size] do
    if selected.isSome && selected != some i then continue
    let state ← saveState
    match ← trial query lhs plan bounds.rewrites with
    | .error reason => discarded := discarded.push (i,reason)
    | .ok result =>
      if winner.isNone then winner := some (i,plan,result)
      else unused := unused.push (i,(← ppExpr result.generalized).pretty)
    state.restore
    budget
  let cut := if selected.isSome then "single proposal"
    else if plans.size > bounds.conjectures then "conjecture limit"
    else if shapes.any (fun s => s.shared.length > bounds.depth) then "depth limit"
    else "grammar exhausted"
  let some (i,recipe,result) := winner
    | throwError "binary auxiliary {if selected.isSome then "replay failed" else cut}, original equality remains\n{discarded}"
  install goal result.proof parents
  budget
  logInfo <| m!"binary {if selected.isSome then "replay" else "discovery"} {i} " ++
    m!"congruence={parents.length} {repr recipe}\n{result.generalized}\n" ++
    m!"rewrites {result.used}\ndiscarded {discarded}\nunused successes {unused}\n" ++
    m!"limits {repr bounds} {cut} raw heartbeats {(← IO.getNumHeartbeats)-begin}"

elab "cpp_aux_binary" : tactic => search {} none
elab "cpp_aux_binary_replay" i:num : tactic => search {} (some i.getNat)
elab "cpp_aux_binary_limited" n:num steps:num : tactic =>
  search {conjectures := n.getNat, rewrites := steps.getNat} none

end Theseus.Framework.Auxiliary.Binary
