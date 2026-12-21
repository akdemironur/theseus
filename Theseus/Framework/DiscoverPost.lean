import Theseus.Framework.MutableInfer

/-! Project pointwise predicates out of an elaborated relational postcondition.
The results are candidate terms for later proof obligations. No predicate
is executed and no declaration is generated here. -/
namespace Theseus.Framework.Buffer.Discovery
open Lean Meta

private abbrev Point := List Int → Int → Nat → Int → Prop

private def conjuncts : Lean.Expr → List Lean.Expr → List Lean.Expr
  | .mdata _ e, acc => conjuncts e acc
  | .app (.app (.const ``And _) lhs) rhs, acc => conjuncts lhs (conjuncts rhs acc)
  | e, acc => e :: acc

/-- Recognize the explicit bounded binder, replacing only reads of this
exact index. Local variable identities distinguish shadowed binders. -/
private def bounded? (a leaf : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let .forallE _ ty rest .default := leaf | return none
  unless ← isDefEq ty (mkConst ``Nat) do return none
  withLocalDeclD `i (mkConst ``Nat) fun i => do
    let .forallE _ bound body .default := (rest.instantiate1 i).consumeMData | return none
    if body.hasLooseBVars then return none
    unless ← isDefEq bound (← mkLT i (← mkAppM ``List.length #[a])) do return none
    withLocalDeclD `value (mkConst ``Int) fun value => do
      let rewritten := body.replace fun t =>
        if t.isAppOfArity ``Mutable.cell 2 && t.appFn!.appArg!.consumeMData == a &&
            t.appArg!.consumeMData == i then some value else none
      unless rewritten.containsFVar value.fvarId! do return none
      return some (← mkLambdaFVars #[i,value] rewritten)

/-- Return closed predicates in source order, retaining multiplicity.
Only direct conjuncts about the current contents qualify. A predicate may
mention the input list and scalar key, but cannot capture the result list,
the return value or an index bound proof. -/
def extractPost (post : Name) : MetaM (Array Lean.Expr) := do
  let .defnInfo d ← getConstInfo post | throwError "expected a postcondition definition"
  unless d.levelParams.isEmpty && (← isDefEq d.type (mkConst ``Mutable.Post)) do
    throwError "expected a definition of type Mutable.Post"
  forallBoundedTelescope d.type (some 4) fun args _ => do
    let #[xs,key,a,_] := args | throwError "postcondition must have four parameters"
    let applied := d.value.betaRev args.reverse (useZeta := true)
    let body ← zetaReduce applied (zetaDelta := false)
    let mut out := #[]
    for leaf in conjuncts body [] do
      let some pred ←
        if leaf.isAppOfArity ``Mutable.Each 2 && leaf.appFn!.appArg!.consumeMData == a then
          pure (some leaf.appArg!)
        else bounded? a leaf
        | continue
      let candidate ← withLocalDeclD `i (mkConst ``Nat) fun i =>
        withLocalDeclD `value (mkConst ``Int) fun value =>
          mkLambdaFVars #[xs,key,i,value] (pred.beta #[i,value])
      if candidate.hasFVar || candidate.hasLooseBVars || candidate.hasMVar then continue
      check candidate
      unless ← isDefEq (← inferType candidate) (mkConst ``Point) do
        throwError "ill-typed pointwise projection"
      let rebuilt := mkApp2 (mkConst ``Mutable.Each) a (candidate.beta #[xs,key])
      unless ← isDefEq rebuilt leaf do
        throwError "pointwise projection does not reconstruct its conjunct"
      out := out.push candidate
    return out

end Theseus.Framework.Buffer.Discovery
