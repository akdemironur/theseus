import Theseus.Framework.Automatic.Read
import Theseus.Framework.Automatic.Gate
import Theseus.Framework.Automatic.Composition
import Theseus.Framework.Client
import Lean.LabelAttribute

/-! Register an interface and its open expression or declaration rules.
Discovery inspects the type of a local contract and the exposed projections
of that contract. The engine never unfolds an implementation theorem. -/
namespace Theseus.Framework.Automatic
open Logic

/-- Named syntax for proving one application against interchangeable
linked library bodies. The Entry premise still checks the real initial state. -/
def statements (p : Program) : List Stmt :=
  match initial p with
  | .live [.exec (.block ss),.endCall "main" .int] [] _ => ss
  | _ => []

structure Provider (p : Program) (α : Type) where
  ledger : Ledger α
  cost : List α → Nat
  clean : ∀ {xs}, Cleanup ledger p xs (cost xs)

register_label_attr cpp_ledger
register_label_attr cpp_operation

theorem null {p : Program} {i j : Info} {n : Int}
    (proof : ∀ m, castValue m i.ty "NullToPointer" (literal j n) = .ok (.ptr .null)) :
    ∀ m, Eval p (.cast i "NullToPointer" (.lit j n)) m (.ptr .null) m :=
  fun m => Eval.cast Eval.lit (by decide) (proof m)

private def position : List Stmt → String
  | .block [.ret (some e)] :: _ | .seq [.decl _ e] :: _ | .eval e :: _ | .branch e .. :: _ | .ret (some e) :: _ => e.info.atLoc
  | _ => ""

open Lean Meta Elab Tactic

private def contract (p : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let mut found := none
  let labels ← labelled `cpp_ledger
  for decl in ← getLCtx do
    if decl.isImplementationDetail || !(← isProp decl.type) then continue
    for label in labels do
      let some pkg ← observing? (mkAppM label #[decl.toExpr]) | continue
      let_expr Provider program _ := ← inferType pkg | continue
      unless ← isDefEq program p do continue
      if found.isSome then throwError "ambiguous registered contracts for {p}"
      found := some (decl.toExpr,pkg)
  return found

private def parameters (source : Lean.Expr) : MetaM (Array (Name × Lean.Expr)) := do
  let some name := (← inferType source).getAppFn.constName? | return #[]
  let mut out := #[(name,source)]
  for field in getStructureFields (← getEnv) name do
    let proof ← mkProjection source field
    if let some key := (← inferType proof).getAppFn.constName? then
      out := out.push (key,proof)
  return out

private def fact (goal proof : Lean.Expr) (depth : Nat) : MetaM (Option Lean.Expr) := do
  let ty ← inferType proof
  if ← isDefEq goal ty then return some proof
  if goal.isAppOf ``Ne && ty.isAppOf ``Ne then
    let other ← mkAppM ``Ne.symm #[proof]
    if ← isDefEq goal (← inferType other) then return some other
  let depth+1 := depth | return none
  unless (← whnf ty).isAppOf ``And do return none
  if let some h ← fact goal (← mkAppM ``And.left #[proof]) depth then return some h
  fact goal (← mkAppM ``And.right #[proof]) depth

local elab "cpp_given" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless !target.hasExprMVar && (target.isAppOf ``Fits || target.isAppOf ``Ne) do
    throwError "expected a range or distinctness premise"
  for decl in ← getLCtx do
    if decl.isImplementationDetail || !(← isProp decl.type) then continue
    if let some proof ← fact target decl.toExpr 8 then
      closeMainGoalUsing `cpp_given (fun _ _ => pure proof)
      return
  throwError "no matching fact"

macro "cpp_edit_slot" : tactic =>
  `(tactic| (
    repeat' first
      | (apply Edit.here; focus rfl)
      | (apply Edit.there; case' miss => first | exact of_decide_eq_true rfl | cpp_given)))

private def slots : TacticM Unit := do
  let goals ← getGoals
  let mut extra : List MVarId := []
  for g in goals do
    unless ← g.isAssigned do
      let ty ← instantiateMVars (← g.getType)
      let body ← whnf ty
      if body.isAppOf ``Edit then
        if body.getAppArgs[5]!.isMVar then throwError "unresolved ledger before binding"
        setGoals [g]
        evalTactic (← `(tactic| cpp_edit_slot))
        for u in ← getGoals do
          if (← whnf (← instantiateMVars (← u.getType))).isAppOf ``Edit then
            throwError "binding does not resolve in the current lexical context"
          extra := u :: extra
  setGoals (goals ++ extra)
  pruneSolvedGoals

/-- Try both sides at each sum, up to three injections. Binding types
only propose paths. Each candidate must unify with the actual tables
and pass lexical lookup, including any competing matching path. -/
private def paths (ty : Lean.Expr) (depth : Nat) : MetaM (Array Term) := do
  let depth+1 := depth | return #[]
  let_expr Sum x y := ← whnf ty | return #[]
  let left ← `(Table.Inclusion.inl _ _)
  let right ← `(Table.Inclusion.inr _ _)
  let mut out := #[left,right]
  for child in ← paths x depth do
    out := out.push (← `(Table.Inclusion.trans $child $left))
  for child in ← paths y depth do
    out := out.push (← `(Table.Inclusion.trans $child $right))
  return out

private def applyOperation (api : Lean.Expr) (kind : Name) : TacticM Unit := do
  let mut params ← parameters api
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.toExpr == api || !(← isProp decl.type) then continue
    if let some name := decl.type.getAppFn.constName? then
      params := params.push (name,decl.toExpr)
  let expression := kind == ``Expression || kind == ``Returning
  let candidates ← if kind == ``Command || expression then do
    let binding := (← instantiateMVars (← getMainTarget)).getAppArgs[0]!
    pure (#[← `(Table.Inclusion.refl _)] ++ (← paths binding 3))
  else pure #[]
  let mut chosen := none
  for label in ← labelled `cpp_operation do
    let decl ← getConstInfo label
    let (args,bis,result) ← forallMetaTelescope decl.type
    let lift := kind == ``Command && result.isAppOf ``Table.Introduction ||
      expression && result.isAppOf ``Table.Operation
    unless lift || result.isAppOf kind do continue
    let some i := bis.findIdx? (·.isExplicit) | continue
    let some name := (← inferType args[i]!).getAppFn.constName? | continue
    for (key,proof) in params do
      unless name == key do continue
      let lemma ← Term.exprToSyntax (← mkConstWithFreshMVarLevels label)
      let supplied ← Term.exprToSyntax proof
      let call ← `(tactic| first | exact $lemma $supplied | apply $lemma $supplied)
      let call ← if lift then `(tactic| first | $call:tactic | refine' $lemma $supplied) else pure call
      let mut attempts := #[call]
      if lift then
        let rule ← Term.exprToSyntax (← mkConstWithFreshMVarLevels
          (if kind == ``Command then ``Table.Introduction.liftWith
           else if kind == ``Returning then ``Table.Operation.returning else ``Table.Operation.liftWith))
        -- Resolve the table by unification with the actual provider. A sum
        -- may have two matching sides. Check them independently, including
        -- lexical lookup, and leave all non-structural premises as goals.
        attempts := #[]
        for inc in candidates do
          attempts := attempts.push (← `(tactic| (apply $rule (h := $inc); case' op => $call:tactic)))
      for invoke in attempts do
        let state ← saveState
        let ok ← observing? do
          evalTactic invoke
          slots
        state.restore
        if ok.isSome then
          if chosen.isSome then throwError "multiple matching operation rules"
          chosen := some invoke
  let some invoke := chosen | throwError "no matching operation rule"
  evalTactic invoke
  slots

elab "cpp_apply_operation" : tactic => focus do
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let some kind := target.getAppFn.constName? | throwError "expected an automatic client goal"
    unless [``Cleanup,``Command,``Expression,``Returning,``Silent,``Local].contains kind do
      throwError "expected an operation"
    let index := if kind == ``Silent then 0 else 2
    let some (api,pkg) ← contract target.getAppArgs[index]! | throwError "missing public contract"
    if kind == ``Cleanup then
      let supplied ← Term.exprToSyntax pkg
      evalTactic (← `(tactic| exact Provider.clean $supplied))
    else
      applyOperation api kind

/-- A parameterized native client can contain a conditional list of
statements. Split the selector only when no concrete source rule can
inspect the next statement, preserving both branches in the proof. -/
local elab "cpp_source_cases" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let_expr Run _ _ _ _ _ _ ss answer := target | throwError "expected a client block"
  let some test := ss.find? fun e =>
    e.isAppOfArity ``Eq 3 && e.getAppArgs[0]!.isConstOf ``Bool &&
    e.getAppArgs[1]!.hasFVar && !e.getAppArgs[1]!.hasExprMVar &&
    !e.getAppArgs[1]!.hasLooseBVars && e.getAppArgs[2]!.isConstOf ``Bool.true
    | throwError "no unresolved boolean source selector"
  let b := test.getAppArgs[1]!
  if let some expanded ← unfoldDefinition? answer then
    if expanded.find? (· == b) |>.isSome then
      let g ← getMainGoal
      replaceMainGoal [← g.change (mkApp target.appFn! expanded)]
  let input ← Term.exprToSyntax b
  evalTactic (← `(tactic| cases ($input)))

private def applyRule : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| first
    | apply Run.innerCall
    | apply Run.inner
    | apply Run.ret
    | apply Run.raise
    | apply Run.branch
    | apply Run.skip
    | apply Run.step
    | apply Command.discard
    | apply Expression.gate false
    | apply Expression.gate true
    | apply Right.short
    | apply Right.more
    | apply Expression.negate
    | apply Expression.literalInt
    | apply Local.literalInt
    | apply Expression.ordered (op := "+")
    | apply Expression.binary
    | apply computeAdd
    | apply compareNull
    | exact null (fun _ => rfl)
    | cpp_apply_operation
    | exact ⟨rfl,rfl⟩
    | rfl
    | exact of_decide_eq_true rfl
    | (unfold Fits; exact of_decide_eq_true rfl)
    | cpp_given
    | cpp_source_cases))

elab "cpp_automatic_step" : tactic => withMainContext do
  let g ← getMainGoal
  let mut tag ← g.getTag
  let target ← instantiateMVars (← getMainTarget)
  if target.isAppOf ``Run then
    if target.getAppArgs[4]!.hasExprMVar || target.getAppArgs[5]!.hasExprMVar then
      throwError "resolve the preceding operation first"
    let ss := target.getAppArgs[6]!
    if let some loc := getStringValue? (← whnf (← mkAppM ``position #[ss])) then
      unless loc.isEmpty do tag := Name.mkSimple loc
  let siblings := (← getGoals).drop 1
  applyRule
  for sub in ← getGoals do
    unless siblings.contains sub do
      let type ← instantiateMVars (← sub.getType)
      unless type.isAppOf ``Run do sub.setTag tag

elab "cpp_automatic_start" : tactic => withMainContext do
  let_expr Complete p _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected a reclamation contract"
  let some (_,pkg) ← contract p | throwError "missing public interface"
  let supplied ← Term.exprToSyntax pkg
  evalTactic (← `(tactic| first
    | (apply Run.catching (Provider.ledger $supplied); case entry => first | rfl | assumption)
    | (apply Run.normal (Provider.ledger $supplied); case entry => first | rfl | assumption)))

/-- The source and the form of a pending operation determine its place
in the client. A rule may decompose it into other forms or subexpressions,
but cannot require itself on the same input. Branches have separate paths. -/
private def operationKey (g : MVarId) : MetaM (Option (Name × Lean.Expr)) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some kind := ty.getAppFn.constName? | return none
  unless [``Command,``Expression,``Returning,``Local,``Silent].contains kind do return none
  let arg := if kind == ``Silent then 1 else 5
  let src := ty.getAppArgs[arg]!
  return some (kind,← whnf src)

/-- Only inspect the selected proof when a premise remains open. The
registered operation supplies its receiver after lexical lookup, even
under sum injections. Keep the C++ site as the Lean case name. -/
private def describeOperation (g : MVarId) (parent : Option MVarId) : MetaM MVarId :=
    g.withContext do
  let some previous := parent | return g
  let some applied ← getExprMVarAssignment? previous | return g
  let applied := (← instantiateMVars applied).consumeMData.headBeta
  let laws ← labelled `cpp_operation
  for arg in applied.getAppArgs do
    let op := arg.consumeMData
    let some rule := op.getAppFn.constName? | continue
    unless laws.contains rule && op.getAppArgs.contains (mkMVar g) do continue
    let_expr Table.Operation _ table _ id receiver next expr _ _ _ := ← inferType op | continue
    let site ← mkAppM ``Info.atLoc #[← mkAppM ``Theseus.Expr.info #[expr]]
    let loc := (getStringValue? (← whnf site)).getD ""
    let root ← whnf (← mkAppM ``Table.root #[table,receiver])
    let preview (e : Lean.Expr) : MetaM String := do
      let text := (← ppExpr e).pretty 160
      return if text.length ≤ 128 then text else (text.take 128).toString ++ "…"
    let caption := s!"receiver {← preview (← whnf id)}, root {← preview root}, next slot {← preview next}"
    let metadata := ({} : MData).setString `theseus.operation rule.toString
    let metadata := metadata.setString `theseus.receiver s!"{caption}, binding {← preview receiver}"
    let metadata := metadata.setString `theseus.callSite loc
    return ← g.change (.mdata metadata (← g.getType))
  return g

elab "cpp_automatic_run" : tactic => do
  let mut work := (← getGoals).map fun g => (g, ([] : List (Name × Lean.Expr)), (none : Option MVarId))
  let mut left := #[]
  let step ← `(tactic| cpp_automatic_step)
  -- Same step limit as Lean's repeat'. Preserve unsolved premises in order.
  for _ in [:100000] do
    let (g,seen,parent) :: rest := work | break
    work := rest
    if ← g.isAssigned then continue
    let key ← operationKey g
    if let some k := key then
      if seen.contains k then
        let tag := (← g.getTag).eraseMacroScopes
        throwError "{tag}: cyclic operation rule for {k.1}, expected a smaller source expression"
    if let some children ← observing? (evalTacticAtRaw step g) then
      let path := match key with | some k => k :: seen | none => seen
      work := children.map (fun next => (next,path,some g)) ++ work
    else
      left := left.push (← describeOperation g parent)
  setGoals (left.toList ++ work.map Prod.fst)

@[tactic cppClient] def automaticClient : Tactic := fun _ => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if !(target.isAppOf ``Complete || target.isAppOf ``VerifiedMain) then throwUnsupportedSyntax
  let some _ ← contract target.getAppArgs[0]! | throwUnsupportedSyntax
  evalTactic (← `(tactic| focus (
    try apply Complete.verified
    cpp_automatic_start
    cpp_automatic_run)))

end Theseus.Framework.Automatic
