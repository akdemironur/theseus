import Theseus.Framework.Segments
import Lean.Elab.Tactic
import Lean.Meta.Tactic.Rewrite
import Lean.Meta.Eqns

/-! Bounded helper search for list equalities. Discover a structurally
decreasing argument from the exposed constructor equation. A changing
empty list may be an accumulator. Generalize it and shared parameters
and try the two append orientations. All inference is local to a goal. -/
namespace Theseus.Framework.Auxiliary
open Lean Meta

abbrev Term := Lean.Expr

structure Bounds where
  conjectures : Nat := 24
  rewrites : Nat := 64
  depth : Nat := 5
  deriving Repr

def defaultBounds : Bounds := {}

structure Shape where
  head : Name
  constructor : Name
  major : Nat
  accum : Nat
  shared : List Nat
  deriving Repr

inductive Orientation
  | before | after
  deriving Repr, DecidableEq

structure Plan where
  shape : Shape
  generalize : List Nat
  side : Orientation
  deriving Repr

/-- Check a constructor equation on the definition itself. Only a
direct recursive call on the exposed tail is accepted. The left
and right applications must agree on the recursive parameter index. -/
private def exposure (name : Name) (args : Array Term) (other : Term) (eqn : Name) :
    MetaM (List Shape) := do
  let type ← inferType (← mkConstWithFreshMVarLevels eqn)
  forallTelescopeReducing type fun _ eq => do
    let some (_,lhs,rhs) := eq.eq? | return []
    unless lhs.isAppOfArity name args.size && rhs.isAppOfArity name args.size do return []
    let left := lhs.getAppArgs
    let right := rhs.getAppArgs
    let mut result := []
    for i in [:args.size] do
      let major := args[i]!
      unless major.isFVar && (← whnf (← inferType major)).isAppOf ``List do continue
      let_expr List.cons _ _ tail := left[i]! | continue
      unless tail.isFVar && tail == right[i]! do continue
      for j in [:args.size] do
        unless args[j]!.isAppOf ``List.nil && left[j]! != right[j]! do continue
        unless ← isDefEq (← inferType args[j]!) (← inferType other) do continue
        let mut changed := []
        let mut stable := []
        for k in [:args.size] do
          if k == i || k == j then continue
          let arg := args[k]!
          unless (other.find? (· == arg)).isSome do continue
          if (← isType arg) || (← isProof arg) then continue
          if left[k]! == right[k]! then stable := stable ++ [k]
          else changed := changed ++ [k]
        result := result ++ [⟨name,eqn,i,j,changed ++ stable⟩]
    return result

/-- Increasing generalization count, then constructor and binder
position. Keep the unmodified RHS and vary only where the accumulator
is appended. A candidate must strictly generalize the parent. -/
def enumerate (lhs rhs : Term) : MetaM (List Plan × Option String) := do
  let some head := lhs.getAppFn.constName? | return ([],some "no defining constant")
  let some eqs ← getEqnsFor? head | return ([],some "no public constructor equations")
  let args := lhs.getAppArgs
  let mut shapes := []
  for name in eqs do
    shapes := shapes ++ (← exposure head args rhs name)
  let mut result := []
  for depth in [:defaultBounds.depth+1] do
    for shape in shapes do
      if shape.shared.length < depth then continue
      for side in [Orientation.before,.after] do
        if result.length == defaultBounds.conjectures then return (result,some "conjecture limit")
        result := result ++ [Plan.mk shape (shape.shared.take depth) side]
  let clipped := shapes.any fun shape => shape.shared.length > defaultBounds.depth
  return (result,if clipped then some "generalization depth limit" else none)

/-- The fixed vocabulary of public algebra is tried before synthesis.
Only equations from the encountered definition and a branch-local IH
may extend it. No user-supplied proof databases or assumed conjectures. -/
def publicRules : List Name :=
  [``List.append_nil,``List.reverseAux_eq_append,``List.reverse_append,``List.reverse_cons,``List.reverse_nil,
   ``List.foldl_append,``List.length_cons,``List.replicate_succ',
   ``Segments.Shape.rows_append,``Segments.Shape.front_append,
   ``List.append_assoc,``List.nil_append,``List.cons_append]

structure Rule where
  label : Name
  proof : Term

def rulesFor (names : List Name) : MetaM (List Rule) :=
  names.mapM fun name => return ⟨name,← mkConstWithFreshMVarLevels name⟩

def rules (head : Name) (ih : Option Term := none) : MetaM (List Rule) := do
  let mut names := []
  for definition in [head,``Segments.Shape.rows,``Segments.Shape.front] do
    if let some eqs ← getEqnsFor? definition then names := names ++ eqs.toList
  let standard ← rulesFor publicRules
  let constructors ← rulesFor names
  return constructors ++ (ih.toList.map fun pf => Rule.mk `tailIH pf) ++ standard

structure Solved where
  proof : Term
  used : List Name

inductive Attempt
  | success (result : Solved)
  | residual (reason : String) (used : List Name)

private def applyRule? (goal : MVarId) (t : Term) (r : Rule) : MetaM (Option MVarId) := do
  let saved ← saveState
  try
    let step ← goal.rewrite t r.proof false {occs := .pos [1],transparency := .reducible}
    if step.mvarIds.isEmpty && step.eNew != t then
      return some (← goal.replaceTargetEq step.eNew step.eqProof)
  catch ex =>
    if ex.isInterrupt || ex.isMaxHeartbeat || ex.isMaxRecDepth then throw ex
  saved.restore
  return none

/-- One occurrence per rewrite, no recursive simplifier or unbounded
backtracking. Repeated goal states terminate the current branch. -/
def normalize (target : Term) (rules : List Rule) (limit : Nat) : MetaM Attempt := do
  let hole ← mkFreshExprMVar target .syntheticOpaque
  let mut goal := hole.mvarId!
  let mut visited := #[]
  let mut labels := []
  for j in [:min limit defaultBounds.rewrites + 1] do
    let t ← instantiateMVars (← goal.getType)
    if visited.contains t then return .residual "rewrite cycle" labels
    visited := visited.push t
    let some (_,lhs,rhs) := t.eq? | return .residual "requires an equality" labels
    if ← isDefEq lhs rhs then
      goal.assign (← mkEqRefl lhs)
      return .success ⟨← instantiateMVars hole,labels⟩
    if j ≥ min limit defaultBounds.rewrites then return .residual "rewrite limit" labels
    let mut progressed := false
    for rule in rules do
      if let some next ← applyRule? goal t rule then
        goal := next
        labels := labels ++ [rule.label]
        progressed := true
        break
    unless progressed do return .residual s!"normal forms differ {(← ppExpr t).pretty}" labels
  return .residual "rewrite limit" labels

/-- Replay a single induction. The sole recursive proof is typed at
the fresh tail variable. It cannot be instantiated at a sibling or at
the full argument. The empty case receives no hypothesis. -/
private def inductionProof (name : Name) (elem motive : Term) (limit : Nat) :
    MetaM Attempt := do
  let nil := mkApp (mkConst ``List.nil [.zero]) elem
  let base := (mkApp motive nil).headBeta
  let zero ← forallTelescope base fun vars conclusion => do
    match ← normalize conclusion (← rules name) limit with
    | .success r => return Attempt.success ⟨← mkLambdaFVars vars r.proof,r.used⟩
    | rest => return rest
  let .success z := zero | return zero
  let list ← inferType nil
  withLocalDeclD `head elem fun hd =>
  withLocalDeclD `tail list fun tl =>
  withLocalDeclD `tailIH (mkApp motive tl).headBeta fun ih => do
    let cons ← mkAppM ``List.cons #[hd,tl]
    let step := (mkApp motive cons).headBeta
    forallTelescope step fun vars conclusion => do
      match ← normalize conclusion (← rules name (some ih)) limit with
      | .residual message steps => return .residual message steps
      | .success r =>
        unless r.used.contains `tailIH do return .residual "induction unnecessary" r.used
        let pf ← mkLambdaFVars (#[hd,tl,ih] ++ vars) r.proof
        let recursor := mkAppN (mkConst ``List.rec [.zero,.zero]) #[elem,motive,z.proof,pf]
        return .success ⟨recursor,z.used ++ [`step] ++ r.used⟩

private def replace (e old fresh : Term) : Term :=
  e.replace fun part => if part == old then some fresh else none

structure Discovery extends Solved where
  generalized : Term

/-- Build a conjecture by abstracting actual subexpressions of the
goal. Specialization at the old seed must recover the exact parent. -/
def replay (lhs rhs : Term) (recipe : Plan) (limit : Nat) :
    MetaM (Except String Discovery) := do
  let args := lhs.getAppArgs
  let major := args[recipe.shape.major]!
  let list ← whnf (← inferType major)
  let_expr List elem := list | return .error "induction argument is not a list"
  let picks := recipe.generalize ++ [recipe.shape.accum]
  let replacements := picks.toArray.map (fun i => args[i]!)
  let types ← replacements.mapM inferType
  let params := types.mapIdx (fun i t => (Name.mkSimple s!"acc{i}",fun _ => pure t))
  withLocalDeclD `input list fun input =>
  withLocalDeclsD params fun fresh => do
    let mut l := replace lhs major input
    let mut r := replace rhs major input
    for old in replacements, new in fresh do
      l := replace l old new
      r := replace r old new
    let acc := fresh.back!
    let right ← match recipe.side with
      | .before => mkAppM ``HAppend.hAppend #[acc,r]
      | .after => mkAppM ``HAppend.hAppend #[r,acc]
    let body ← mkForallFVars fresh (← mkEq l right)
    let motive ← mkLambdaFVars #[input] body
    let conjecture ← mkForallFVars #[input] body
    let trial ← inductionProof recipe.shape.head elem motive limit
    match trial with
    | .residual reason steps => return .error s!"{reason} after {steps}"
    | .success sol =>
      let pf ← instantiateMVars sol.proof
      if pf.hasMVar || pf.hasSorry then return .error "incomplete helper"
      Meta.check pf
      unless ← isDefEq (← inferType pf) conjecture do return .error "helper type changed"
      let specialized := mkAppN (mkApp pf major) replacements
      let result ← match recipe.side with
        | .before => pure specialized
        | .after => mkEqTrans specialized (← mkAppM ``List.append_nil #[rhs])
      return .ok ⟨⟨result,sol.used⟩,conjecture⟩

end Theseus.Framework.Auxiliary
