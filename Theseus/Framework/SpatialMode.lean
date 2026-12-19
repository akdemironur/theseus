import Theseus.Framework.Spatial
import Lean.Elab.Tactic
import Lean.LabelAttribute

/-! Demand-driven resource search. Direct matches take priority over
    closing a borrow and over the supplied and registered entailments. -/
namespace Theseus.Framework
open Lean Meta Elab Tactic Iris.BI

/-- Backward resource laws. Give an entailment or a bi-entailment. -/
register_label_attr cpp_resource

namespace Spatial

private def components (p : Lean.Expr) : Option (Lean.Expr × Lean.Expr) := do
  let_expr BIBase.sep _ _ a b := p | none
  return (a,b)

private def frame (proof : Lean.Expr) : MetaM Lean.Expr := do
  let_expr Take _ _ rest := ← inferType proof | throwError "expected a resource extraction"
  instantiateMVars rest

private def attempt (t : MetaM (Option Lean.Expr)) : MetaM (Option Lean.Expr) := do
  let s ← saveState
  if let some e ← t then return some e
  s.restore
  return none

private def exactLeaf (depth : Nat) (src need : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let depth+1 := depth | throwError "resource tree exceeds depth limit"
  if ← withReducible (isDefEqGuarded src need) then
    return some (← mkAppM ``Take.self #[src])
  let some (a,b) := components src | return none
  if let some p ← exactLeaf depth a need then
    let name := if (← frame p).isAppOf ``BIBase.emp then ``Take.first else ``Take.left
    return some (← mkAppM name #[p,b])
  if let some p ← exactLeaf depth b need then
    let name := if (← frame p).isAppOf ``BIBase.emp then ``Take.last else ``Take.right
    return some (← mkAppM name #[a,p])
  return none

private def obligations (depth : Nat) (src : Lean.Expr) : List Lean.Expr := Id.run do
  let depth+1 := depth | return []
  return if src.isAppOf ``BIBase.forall then [src]
  else match components src with
  | some (a,b) => obligations depth a ++ obligations depth b
  | none => []

/-- The fuel bounds the depth of registered transformations, independently
    of the number of ordinary separating conjunctions. -/
private def search (depth : Nat) (src need : Lean.Expr) (laws : Array Lean.Expr)
    (fuel : Nat) (seen : List (Lean.Expr × Lean.Expr)) : MetaM (Option Lean.Expr) := do
  let depth+1 := depth | throwError "resource search exceeds depth limit"
  let src ← instantiateMVars src
  let need := (← instantiateMVars need).headBeta
  if let some p ← exactLeaf 128 src need then return some p
  if need.isAppOf ``BIBase.emp then return some (← mkAppM ``Take.nothing #[src])
  if seen.contains (src,need) then return none
  let path := (src,need) :: seen
  if let some (a,b) := components need then
    if let some p ← attempt do
      let some p ← search depth src a laws fuel path | return none
      if let some q ← search depth (← frame p) b laws fuel path then
        return some (← mkAppM ``Take.pair #[p,q])
      -- An exclusive proposition may never be duplicated by a retry.
      let copy ← try mkAppM ``Take.repeatable #[p] catch _ => return none
      let some q ← search depth (← frame copy) b laws fuel path | return none
      return some (← mkAppM ``Take.pair #[copy,q])
    then return some p
  if need.isAppOf ``BIBase.pure then
    let φ := need.appArg!
    let h ← mkFreshExprMVar φ .syntheticOpaque `pureFact
    return some (← mkAppM ``Take.facts #[src,h])
  if need.isAppOf ``BIBase.exists then
    let α := need.appFn!.appArg!
    let phi := need.appArg!
    let x ← mkFreshExprMVar α
    if let some p ← search depth src (mkApp phi x) laws fuel path then
      unless (← instantiateMVars x).hasExprMVar do
        return some (← mkAppOptM ``Take.witness #[none,none,α,phi,x,p])
    return none
  if fuel == 0 then return none
  -- A focus law returns a universally quantified wand. Remove that
  -- particular wand first so it cannot be used to prove its own input.
  for token in obligations 128 src do
    if let some proof ← attempt do
      let_expr BIBase.forall _ _ α phi := token | return none
      let x ← mkFreshExprMVar α
      let body := (mkApp phi x).headBeta
      let_expr BIBase.wand _ _ lhs rhs := body | return none
      unless ← withReducible (isDefEqGuarded rhs need) do return none
      let some held ← exactLeaf 128 src token | return none
      let some input ← search depth (← frame held) lhs laws (fuel-1) path | return none
      if (← instantiateMVars x).hasExprMVar then return none
      return some (← mkAppOptM ``Take.restore
        #[src,lhs,rhs,← frame input,← frame held,α,phi,x,← mkEqRefl body,held,input])
    then return some proof
  for law in laws do
    if let some proof ← attempt do
      let (args,infos,result) ← forallMetaTelescope (← inferType law)
      let term := mkAppN law args
      let (lhs,rhs,term) ← match_expr result with
        | BIBase.Entails _ _ l r => pure (l,r,term)
        | BIBase.BiEntails _ _ l r => pure (l,r,← mkAppM ``BIBase.BiEntails.mp #[term])
        | _ => throwError "resource law must return an Iris entailment, got {result}"
      let whole ← withReducible (isDefEqGuarded rhs need)
      if !whole then
        let some (part,_) := components rhs | return none
        unless ← withReducible (isDefEqGuarded part need) do return none
      if let .mvar id := lhs then
        unless ← id.isAssigned do return none
      let some p ← search depth src lhs laws (fuel-1) path | return none
      -- A local lookup fact may determine an otherwise hidden payload.
      -- Only proof assumptions whose types actually unify can do this.
      for arg in args do
        unless ← arg.mvarId!.isAssigned do
          let ty ← instantiateMVars (← inferType arg)
          if ty.hasExprMVar && (← isProp ty) then
            if let some id ← findLocalDeclWithType? ty then
              arg.mvarId!.assign (mkFVar id)
      for arg in args, info in infos do
        unless ← arg.mvarId!.isAssigned do
          let ty ← instantiateMVars (← inferType arg)
          if info.isInstImplicit then
            let some inst ← synthInstance? ty | return none
            arg.mvarId!.assign inst
          else
            unless ← isProp ty do return none
            arg.mvarId!.setTag (law.getAppFn.constName?.getD `resourceLaw)
      let rest ← frame p
      let name := if whole then ``Take.after else
        if rest.isAppOf ``BIBase.emp then ``Take.only else ``Take.focus
      return some (← mkAppM name #[p,← instantiateMVars term])
    then return some proof
  return none

private def solve (g : MVarId) (extra : Array Lean.Expr) : MetaM (List MVarId) := g.withContext do
  let laws := extra ++ (← (← labelled `cpp_resource).mapM mkConstWithFreshMVarLevels)
  let target ← instantiateMVars (← g.getType)
  let (src,need,complete) ← match_expr target with
    | BIBase.Entails _ _ a b => pure (a,b,true)
    | Take a b _ => pure (a,b,false)
    | _ => throwError "expected P ⊢ Q or Take P Q F"
  let some p ← search 128 src need laws 8 [] |
    throwError "missing resource or rule for {need}\navailable resources: {src}"
  let rest ← frame p
  if complete && !rest.isAppOf ``BIBase.emp then
    throwError "unused frame {rest}\nrequested resources: {need}"
  let result ← if complete then mkAppM ``Take.finish #[p] else pure p
  unless ← isDefEq target (← inferType result) do
    throwError "computed frame {rest} does not match {target}"
  let result ← instantiateMVars result
  let pending ← getMVarsNoDelayed result
  g.assign result
  return pending.toList

private def bindings (depth : Nat) (p : Lean.Expr) : List Lean.Expr := Id.run do
  let depth+1 := depth | return []
  if p.isAppOf ``BIBase.pure || p.isAppOf ``BIBase.exists then return [p]
  let some (a,b) := components p | return []
  return bindings depth a ++ bindings depth b

section
open Logic Iris
local bi (IProp CppGF)

/- Keep the output frame outside the binder. In particular an inferred
   frame cannot capture a local witness introduced by the tactic. -/
private theorem unpackPure {P Q F G : Assertion} {φ : Prop}
    (h : Take P iprop(⌜φ⌝) F) (k : φ → Take F Q G) : Take P Q G :=
  h.use (Take.pureLeft k)

private theorem unpackExists {P Q F G : Assertion} {α : Type} {Φ : α → Assertion}
    (h : Take P iprop(∃ x, Φ x) F) (k : ∀ x, Take iprop(Φ x ∗ F) Q G) : Take P Q G :=
  h.use (Take.existsLeft k)
end

private def unpack (index : Nat) : TacticM Unit := liftMetaTactic fun g => g.withContext do
  let target ← instantiateMVars (← g.getType)
  let (src,q,out) ← match_expr target with
    | BIBase.Entails _ _ p q => pure (p,q,none)
    | Take p q f => pure (p,q,some f)
    | _ => throwError "expected P ⊢ Q or Take P Q F"
  let some leaf := (bindings 128 src)[index]? | throwError "no pure or existential premise"
  let some proof ← exactLeaf 128 src leaf | throwError "could not expose {leaf}"
  let rest ← frame proof
  let pureLeaf := leaf.isAppOf ``BIBase.pure
  let [sub] ← if let some f := out then do
      let rule ← if pureLeaf then mkAppOptM ``unpackPure #[src,q,rest,f,none,proof]
        else mkAppOptM ``unpackExists #[src,q,rest,f,none,none,proof]
      -- The output metavariable belongs to the outer rule. Only the
      -- elimination premise is a new goal.
      g.applyN rule 1
    else do
      let [sub] ← g.apply (← mkAppOptM ``Take.use #[src,leaf,q,rest,proof])
        | throwError "unresolved frame parameters"
      sub.apply (mkConst (if pureLeaf then ``Take.pureLeft else ``Take.existsLeft))
    | throwError "cannot expose {leaf}"
  let (_,sub) ← sub.intro1P
  pure [sub]

/-- Open one pure or existential hypothesis. The frame remains mandatory. -/
elab "cpp_unpack" : tactic => unpack 0

syntax "cpp_gather" (" [" term,* "]")? : tactic
elab_rules : tactic
| `(tactic| cpp_gather $[[$rules,*]]?) => withMainContext do
  let mut extra := #[]
  if let some rs := rules then
    for stx in rs.getElems do
      let law ← Term.elabTerm stx none
      extra := extra.push law
  liftMetaTactic fun goal => solve goal extra

-- Attempt a direct solution first, then open only as much as needed.
-- Divide the remaining budget among siblings so a failed search over
-- unrelated existential packages cannot enumerate their permutations.
private def expose (finish : Syntax) (fuel : Nat) : TacticM Unit := do
  if (← observing? (evalTactic finish)).isSome then return
  let fuel+1 := fuel | throwError "resource opening budget reached"
  let_expr Take p _ _ := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
  let n := (bindings 128 p).length
  for i in [0:min n (fuel+1)] do
    if (← observing? do
      unpack i
      evalTactic (← `(tactic| subst_vars))
      expose finish (fuel / n)).isSome then return
  throwError "no opening closed the extraction"
termination_by fuel
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

syntax "cpp_spatial" (" [" term,* "]")? : tactic
elab_rules : tactic
| `(tactic| cpp_spatial $[[$rules,*]]?) => focus do
  let gather ← `(tactic| cpp_gather $[[$rules,*]]? <;> first | assumption | rfl | omega | skip)
  let target ← instantiateMVars (← getMainTarget)
  if target.isAppOfArity ``Take 3 then
    let p := target.getAppArgs[0]!
    unless (bindings 128 p).isEmpty do
      let finish ← `(tactic| solve | ($gather:tactic))
      if (← observing? do
        evalTactic (← `(tactic| subst_vars))
        expose finish 128).isSome then return
  -- Preserve the original entailment behavior and leave actionable
  -- residual goals if a complete extraction is unavailable.
  evalTactic (← `(tactic| ((repeat cpp_unpack); subst_vars; $gather:tactic)))

/-- Apply an action or indexed rule to part of the current ownership.
    Leave the extraction or continuation entailment open on failure. -/
syntax "cpp_frame_step " term:arg (" [" term,* "]")? : tactic
macro_rules
| `(tactic| cpp_frame_step $step $[[$rules,*]]?) =>
  `(tactic| (
    first
      | apply Take.rule $step
        case' post => intro _ _ _
      | apply Take.action $step
    case' h => try cpp_spatial $[[$rules,*]]?
    case' post => try cpp_spatial $[[$rules,*]]?))

end Spatial
end Theseus.Framework

namespace Theseus.Framework
open Logic Logic.Indexed

/-- Verify one int assignment after the source rules have justified
    evaluation of the right operand and the left location. -/
macro "cpp_store_int " rhs:term:arg " at " lhs:term:arg : tactic =>
  `(tactic| (
    intro k vs
    cpp_frame_step (Expression.assign (t := .int) $rhs $lhs trivial k vs)))

end Theseus.Framework
