import Theseus.Framework.Obligations
import Theseus.Framework.Occurrence
import Lean.LabelAttribute
import Theseus.Interface.Evidence

/-- Include a theorem in bounded, scoped type lookup at proof checkpoints. -/
register_label_attr theseus_law

namespace Theseus.Framework.VC.Inspect
open Lean Meta Elab Tactic

structure Node where
  id : Occurrence
  goal : MVarId
  parent : Option Occurrence := none
  selection : Json := .null

def capture : TacticM (List Node) := do
  let some root ← Term.getDeclName? | throwError "expected named proof"
  let gs ← getUnsolvedGoals
  return gs.zipIdx.map fun (g,i) => {id := ⟨root,if gs.length == 1 then [] else [i]⟩, goal := g}

private def expanded (e : Lean.Expr) : MetaM String :=
  withOptions (fun o => o.setBool `pp.all true) do
    return (← ppExpr (← instantiateMVars e)).pretty 120

private def details (ty : Lean.Expr) : MetaM Json := do
  let fields (role : String) (args : List (String × Lean.Expr)) : MetaM Json := do
    let rows ← args.mapM fun (key,e) => do pure (key,toJson (← expanded e))
    return Json.mkObj (("role",toJson role) :: rows)
  -- Observe the optional owner ledger only when present. Importing its
  -- implementation here would expose the library to unrelated open proofs.
  let t := ty.consumeMData
  if t.isAppOf `Theseus.Induction.Valid then
    if let #[_,_,p,j] := t.getAppArgs then
      return ← fields "invariant" [("problem",p),("candidate",j)]
  if t.isAppOf `Theseus.Framework.Automatic.Right then
    if let #[_,_,p,xs,n,stop,_,b,v,ys,d] := t.getAppArgs then
      return ← fields "short circuit" [("program",p),("before",xs),("after",ys),("slots",n),
        ("stop",stop),("choice",b),("value",v),("charge",d)]
  if t.isAppOf `Theseus.Framework.Automatic.Expression then
    if let #[_,_,p,xs,n,_,v,ys,d] := t.getAppArgs then
      return ← fields "expression" [("program",p),("before",xs),("after",ys),("slots",n),
        ("value",v),("charge",d)]
  match_expr t with
  | Logic.RefSpec p name x y z =>
    fields "reference contract" [("program",p),("requested",← mkAppM ``Logic.refName #[name]),
      ("input",x),("restored",y),("result",z)]
  | Logic.Source.Body p id x _ y z =>
    fields "reference body" [("program",p),("binding",id),("input",x),("restored",y),("result",z)]
  | Buffer.Contract p key domain cost update =>
    fields "range contract" [("program",p),("requested",key),("domain",domain),
      ("charge",cost),("update",update)]
  | Buffer.Runs p input env cost xs _ q =>
    fields "range commands" [("program",p),("input",input),("bindings",env),
      ("slots",cost),("slice",xs),("continuation",q)]
  | Activation.Cleaning p _ _ pending queue _ own held q =>
    fields "cleanup" [("program",p),("exit",pending),("queue",queue),("owned",own),
      ("private",held),("continuation",q)]
  | Logic.Indexed.Rule _ p _ _ own _ _ post =>
    fields "indexed rule" [("program",p),("owned",own),("exits",post)]
  | Statement γ p s m own post =>
    fields "indexed statement" [("program",p),("ghost",γ),("statement",s),
      ("entry",m),("owned",own),("exits",post)]
  | Logic.Indexed.Expression γ p e m own post =>
    fields "indexed expression" [("program",p),("ghost",γ),("expression",e),
      ("entry",m),("owned",own),("exits",post)]
  | Take own need frame => fields "extraction" [("owned",own),("required",need),("frame",frame)]
  | Iris.BI.BIBase.Entails _ _ own need => fields "entailment" [("owned",own),("required",need)]
  | _ => fields "premise" []

private def selected (proof : Lean.Expr) (fallback : Json) : MetaM Json := do
  let some key := proof.getAppFn.constName? | return fallback
  unless [``Definition.refSpec,``Definition.write,``Buffer.implement].contains key do return fallback
  for arg in proof.getAppArgs do
    let_expr Definition p := ← inferType arg | continue
    let fn ← mkAppM ``Definition.fn #[arg]
    let name ← whnf (← mkAppM ``Func.name #[fn])
    return Json.mkObj [("program",toJson (← expanded p)), ("key",toJson (← expanded name)),
      ("evidence",toJson (← expanded arg))]
  return fallback

/-- These are suggestions only. Unification cannot assign any metavariable
    of the live goal. Actual application is separately checked by replay. -/
private def matchingLaws (target : Lean.Expr) : MetaM (Array Json) := do
  let env ← getEnv
  let mut out := #[]
  let names := (← labelled `theseus_law).push `App.correct
  for name in names.toList.eraseDups.take 32 do
    let some info := env.find? name | continue
    unless info.isTheorem do continue
    let matchesTarget ← withoutModifyingState <| withNewMCtxDepth <| withTransparency .reducible do
      let t ← inferType (← mkConstWithFreshMVarLevels name)
      if ← isDefEq t target then return true
      let (_,_,conclusion) ← forallMetaTelescope t
      isDefEq conclusion target
    if matchesTarget then
      let origin := (env.getModuleIdxFor? name).map fun i => env.header.moduleNames[i.toNat]!
      out := out.push (Json.mkObj [("name", toJson name.toString),
        ("module", toJson (origin.getD env.mainModule).toString),
        ("type",toJson (← ppExpr info.type).pretty),("status",toJson "type_match")])
      if out.size == 8 then break
  return out

/-- A theorem of type `Q → ¬ P` is not a refutation of `P` unless Q was
also supplied. Require a fully instantiated term, with no open premises. -/
private def refutations (target : Lean.Expr) : MetaM (Array Json) := do
  let mut hits := #[]
  let names ← labelled `theseus_refutation
  if names.isEmpty || target.hasMVar || !(← isProp target) then return hits
  for name in names.toList.eraseDups.take 32 do
    let some info := (← getEnv).find? name | continue
    unless info.isTheorem do continue
    let found ← withoutModifyingState <| withNewMCtxDepth <| withTransparency .reducible do
      let proof ← mkConstWithFreshMVarLevels name
      let (args,_,body) ← forallMetaTelescope (← inferType proof)
      unless ← isDefEq body (mkNot target) do return false
      let term ← instantiateMVars (mkAppN proof args)
      return !term.hasMVar
    if found then hits := hits.push (toJson name.toString)
    if hits.size == 8 then break
  return hits

def describe (n : Node) : MetaM Json := n.goal.withContext do
  let ty ← instantiateMVars (← n.goal.getType)
  let c ← source (context (← n.goal.getTag)) ty
  let c ← withTransparency .all do
    match_expr ty.consumeMData with
    | Statement _ _ stmt _ own _ =>
      span stmt {c with kind := "statement", resources := (← ppExpr own).pretty}
    | Logic.Indexed.Expression _ _ expr _ own _ =>
      span expr {c with kind := "expression", resources := (← ppExpr own).pretty}
    | _ => pure c
  let mut locals := #[]
  for d in ← getLCtx do
    locals := locals.push <| Json.mkObj [
      ("index", toJson d.index), ("name",toJson d.userName.toString),
      ("binder",toJson (reprStr d.binderInfo)), ("kind",toJson (reprStr d.kind)),
      ("type",toJson (← expanded d.type)), ("value",toJson (← d.value?.mapM expanded))]
  return Json.mkObj [
    ("parent",toJson (n.parent.map Occurrence.render)), ("declaration",n.selection),
    ("details",← details ty), ("matches",toJson (← matchingLaws ty)),
    ("refutations", toJson (← refutations ty)),
    ("occurrence",toJson n.id.render), ("path",toJson n.id.path), ("label",toJson c.route),
    ("phase",toJson c.kind), ("rule",toJson c.rule), ("resources",toJson c.resources),
    ("first",toJson c.first), ("last",toJson c.last), ("locals",Json.arr locals),
    ("target",toJson (← ppExpr ty).pretty), ("expanded",toJson (← expanded ty))]

private def unchanged (old new : MetavarDecl) : Bool := Id.run do
  unless old.userName == new.userName && old.type == new.type &&
      old.lctx.getFVarIds == new.lctx.getFVarIds && old.depth == new.depth &&
      old.localInstances.size == new.localInstances.size do return false
  for x in old.localInstances, y in new.localInstances do
    unless x.className == y.className && x.fvar == y.fvar do return false
  for x in old.lctx do
    let some y := new.lctx.find? x.fvarId | return false
    unless x.type == y.type && x.userName == y.userName && x.kind == y.kind &&
        x.binderInfo == y.binderInfo && x.value? == y.value? do return false
  return true

private def validate (before : MetavarContext) (node : Node) (rest : List MVarId) : MetaM Unit := do
  for (g,decl) in before.decls do
    if g != node.goal && !before.eAssignment.contains g && !before.dAssignment.contains g then
      if ← g.isAssignedOrDelayedAssigned then throwError "assigned another metavariable"
      unless unchanged decl (← g.getDecl) do throwError "changed another goal or local context"
  for (u,_) in before.lDecls do
    unless before.lAssignment.contains u do
      if ← isLevelMVarAssigned u then throwError "assigned a shared universe"
  let proof ← instantiateMVars (mkMVar node.goal)
  if proof.hasSorry then throwError "admission"
  let holes ← getMVarsNoDelayed proof
  unless rest.eraseDups == rest && holes.size == rest.length &&
      rest.all (fun g => holes.contains g && !before.decls.contains g) do
    throwError "missing or foreign child"

def attempt (nodes : List Node) (path : List Nat) (action : Syntax) (probe : Bool) :
    TacticM (List Node × Json × Option String) := do
  let [n] := nodes.filter (·.id.path == path) | throwError "absent or ambiguous occurrence"
  let saved ← Tactic.saveState
  try
    let before ← getMCtx
    let rest ← withoutRecover <| evalTacticAt action n.goal
    validate before n rest
    let proof := (← instantiateMVars (mkMVar n.goal)).consumeMData.headBeta
    let checkpoint ← Tactic.saveState
    let selection ← n.goal.withContext do selected proof n.selection
    checkpoint.restore true
    let children : List Node := rest.zipIdx.map fun (g,i) =>
      {id := n.id.child i, goal := g, parent := some n.id, selection}
    let trace := Json.mkObj [
      ("head",toJson (proof.getAppFn.constName?.map Name.toString)),
      ("constants",toJson (proof.getUsedConstants.map Name.toString)),
      ("requiredChildren",toJson (children.map (·.id.render)))]
    let next := nodes.flatMap fun m => if m.goal == n.goal then children else [m]
    if probe then
      saved.restore true
      return (nodes,trace,none)
    setGoals (next.map Node.goal)
    return (next,trace,none)
  catch ex =>
    saved.restore true
    if ex.isInterrupt then throw ex
    return (nodes,.null,some (← ex.toMessageData.toString))

private def snapshot (n : Node) : TacticM Json := do
  let saved ← Tactic.saveState
  try describe n finally saved.restore true

declare_syntax_cat cppInspectStep
syntax "cpp_probe_at" "[" num,* "]" " => " tacticSeq : cppInspectStep
syntax "cpp_replay_at" "[" num,* "]" " => " tacticSeq : cppInspectStep
syntax "cpp_inspect" ("|" cppInspectStep)* : tactic

elab_rules : tactic
| `(tactic| cpp_inspect $[| $steps:cppInspectStep]*) => do
  let mut nodes ← capture
  let mut firstFailure : Option Nat := none
  let mut trials := #[]
  for step in steps do
    let (path,act,probe) ← match step with
      | `(cppInspectStep| cpp_probe_at [$xs:num,*] => $t:tacticSeq) =>
        pure (xs.getElems.toList.map (·.getNat),t.raw,true)
      | `(cppInspectStep| cpp_replay_at [$xs:num,*] => $t:tacticSeq) =>
        pure (xs.getElems.toList.map (·.getNat),t.raw,false)
      | _ => throwUnsupportedSyntax
    let [chosen] := nodes.filter (·.id.path == path) | throwError "absent or ambiguous occurrence"
    let original ← snapshot chosen
    let (next,proof,err) ← attempt nodes path act probe
    let trial := Json.mkObj [("before",original), ("alternative",toJson probe),
      ("committed",toJson (!probe && err.isNone)), ("proof",proof), ("failure",toJson err)]
    trials := trials.push trial
    nodes := next
    if firstFailure.isNone && err.isSome then firstFailure := some (trials.size-1)
    if !probe && err.isSome then break
  let rows ← nodes.mapM snapshot
  let result := Json.mkObj [("schema",toJson 2), ("trials",Json.arr trials), ("remaining",toJson rows),
    ("firstFailure",toJson firstFailure)]
  logInfo m!"{result.compress}"

end Theseus.Framework.VC.Inspect

namespace Theseus.Framework.VC.Inspect
open Lean Meta Elab Tactic

/-- Reusable evidence at a particular proof point. The kernel sees exactly
    the current telescope. No unconstrained or admitted proof can escape. -/
elab "cpp_fact " label:ident " : " claim:term " := " value:term : tactic => withMainContext do
  let ty ← instantiateMVars (← elabTerm claim (some (mkSort .zero)))
  let proof ← instantiateMVars (← elabTerm value (some ty))
  if ty.hasMVar || proof.hasMVar || proof.hasSorry then throwError "unresolved fact"
  let env ← getEnv
  let ctx ← instantiateLCtxMVars (← getLCtx)
  let actual ← ofExceptKernelException (Kernel.check (.ofKernelEnv env.checked.get) ctx proof)
  let .ok true := Kernel.isDefEq env ctx actual ty | throwError "local fact has the wrong type"
  for constant in proof.getUsedConstants do
    for ax in ← collectAxioms constant do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unapproved assumption {ax}"
  let (_,g) ← (← (← getMainGoal).assert label.getId ty proof).intro1P
  replaceMainGoal [g]

/-- Record a bounded step independently of logical identity. -/
elab "cpp_meter " step:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic step
  let cost := (← IO.getNumHeartbeats) - start
  logInfo m!"{(Json.mkObj [("stepHeartbeats",toJson cost)]).compress}"

end Theseus.Framework.VC.Inspect
