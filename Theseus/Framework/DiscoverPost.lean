import Theseus.Framework.MutableCall
import Theseus.Framework.MutableVC
import Theseus.Framework.DiscoverQuery

/-! Project pointwise predicates out of an elaborated relational postcondition.
The results are candidate terms for later proof obligations. No predicate
is executed and no declaration is generated here. -/
namespace Theseus.Framework.Buffer.Discovery
open Lean Meta

private abbrev Point := List Int → Int → List Int → Nat → Int → Prop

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
mention either list, including relations between different cells, and the
scalar key. The return value and bound proofs cannot escape their scope. -/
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
          mkLambdaFVars #[xs,key,a,i,value] (pred.beta #[i,value])
      if candidate.hasFVar || candidate.hasLooseBVars || candidate.hasMVar then continue
      check candidate
      unless ← isDefEq (← inferType candidate) (mkConst ``Point) do
        throwError "ill-typed pointwise projection"
      let rebuilt := mkApp2 (mkConst ``Mutable.Each) a (candidate.beta #[xs,key,a])
      unless ← isDefEq rebuilt leaf do
        throwError "pointwise projection does not reconstruct its conjunct"
      out := out.push candidate
    return out

/-- Propose the opposite side of one return equation. A natural
witness gives an integer observation by the same embedding as Value.num.
Reject output-dependent equations, including self references. -/
private def reduction? (space : Option Space) (cut : Option Lean.Expr)
    (xs key a target leaf : Lean.Expr) (natural : Bool) : MetaM (Option Lean.Expr) := do
  unless leaf.isAppOfArity ``Eq 3 do return none
  let l := leaf.appFn!.appArg!.consumeMData
  let r := leaf.appArg!.consumeMData
  unless l == target || r == target do return none
  if space.any (·.projects xs key a target leaf cut) then return none
  let val := if l == target then r else l
  unless val.containsFVar xs.fvarId! do return none
  unless natural || val.isAppOfArity ``Theseus.Value.num 1 do return none
  let term ← if natural then mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some val]
    else pure val.appArg!
  let candidate ← mkLambdaFVars #[xs,key] term
  if candidate.hasFVar || candidate.hasLooseBVars || candidate.hasMVar then return none
  check candidate
  let original := if natural then mkApp (mkConst ``Int.ofNat) val else val.appArg!
  unless ← isDefEq (candidate.beta #[xs,key]) original do
    throwError "scalar projection does not reconstruct its conjunct"
  return some candidate

/-- Keep the first non-affine observation in source order, whether it
binds the return directly or specifies its natural witness. Check the
entire postcondition independently at loop exit. -/
def extractReduction (post : Name) (space : Option Space := none) : MetaM (Array Lean.Expr) := do
  let .defnInfo d ← getConstInfo post | throwError "expected a postcondition definition"
  unless d.levelParams.isEmpty && (← isDefEq d.type (mkConst ``Mutable.Post)) do
    throwError "expected a definition of type Mutable.Post"
  forallBoundedTelescope d.type (some 4) fun args _ => do
    let #[xs,key,a,ret] := args | throwError "postcondition must have four parameters"
    let applied := d.value.betaRev args.reverse (useZeta := true)
    let body ← zetaReduce applied (zetaDelta := false)
    let cut ← match space with
      | some s => s.boundCut? post xs key
      | none => pure none
    for leaf in conjuncts body [] do
      if let some c ← reduction? space cut xs key a ret leaf false then return #[c]
      let found ← withResultWitness ret leaf none fun t parts => do
        for part in parts do
          if let some c ← reduction? space cut xs key a t part true then return some c
        return none
      if let some c := found then return #[c]
    return #[]

/-- Generalize a specification x[j] = F(input, key, j+1) to a
    candidate function of the current boundary. Reject other occurrences
    of j, the output array or the element. Reapply at j+1 and check
    reconstruction before exposing the candidate to the search. -/
def shiftedResults (points : Array Lean.Expr) : MetaM (Array Lean.Expr) := do
  let mut out := #[]
  for point in points do
    let found ← lambdaTelescope point fun args body => do
      let #[xs,key,_,j,x] := args | return none
      unless body.isAppOfArity ``Eq 3 do return none
      let l := body.appFn!.appArg!.consumeMData
      let r := body.appArg!.consumeMData
      unless l == x || r == x do return none
      let rhs := if l == x then r else l
      unless rhs.containsFVar xs.fvarId! do return none
      withLocalDeclD `boundary (mkConst ``Nat) fun n => do
        let lifted := rhs.replace fun t =>
          if t.isAppOfArity ``Nat.succ 1 && t.appArg!.consumeMData == j then some n
          else if t.isAppOfArity ``HAdd.hAdd 6 && t.appFn!.appArg!.consumeMData == j then some n
          else none
        unless lifted.containsFVar n.fvarId! do return none
        let candidate ← mkLambdaFVars #[xs,key,n] lifted
        if candidate.hasLooseBVars || candidate.hasMVar || candidate.hasFVar then return none
        check candidate
        let succ := mkApp (mkConst ``Nat.succ) j
        unless ← isDefEq (candidate.beta #[xs,key,succ]) rhs do return none
        return some candidate
    if let some f := found then out := out.push f
  return out

private abbrev ReturnedPoint := List Int → Int → Nat → Nat → Int → Prop

private def fromWitness (xs key a ret leaf : Lean.Expr) : MetaM (Array Lean.Expr) := do
  withResultWitness ret leaf #[] fun t parts => do
    let mut out := #[]
    for part in parts do
      unless part.isAppOfArity ``Mutable.Each 2 && part.appFn!.appArg!.consumeMData == a do continue
      let candidate ← withLocalDeclD `i (mkConst ``Nat) fun i =>
        withLocalDeclD `value (mkConst ``Int) fun value =>
          mkLambdaFVars #[xs,key,t,i,value] (part.appArg!.beta #[i,value])
      if candidate.hasFVar || candidate.hasLooseBVars || candidate.hasMVar then continue
      check candidate
      unless ← isDefEq (← inferType candidate) (mkConst ``ReturnedPoint) do
        throwError "ill-typed result predicate"
      let rebuilt := mkApp2 (mkConst ``Mutable.Each) a (candidate.beta #[xs,key,t])
      unless ← isDefEq rebuilt part do
        throwError "result predicate does not reconstruct its conjunct"
      out := out.push candidate
    return out

/-- Collect closed five-argument predicates in conjunct order. Keep
separate result binders independent, including when they share a name.
A result equation under an implication or in another existential cannot
authorize a projection. Ordinary top-level predicates use extractPost. -/
def extractReturned (post : Name) : MetaM (Array Lean.Expr) := do
  let .defnInfo d ← getConstInfo post | throwError "expected a postcondition definition"
  unless d.levelParams.isEmpty && (← isDefEq d.type (mkConst ``Mutable.Post)) do
    throwError "expected a definition of type Mutable.Post"
  forallBoundedTelescope d.type (some 4) fun args _ => do
    let #[xs,key,a,ret] := args | throwError "postcondition must have four parameters"
    let applied := d.value.betaRev args.reverse (useZeta := true)
    let body ← zetaReduce applied (zetaDelta := false)
    let mut out := #[]
    for leaf in conjuncts body [] do
      out := out ++ (← fromWitness xs key a ret leaf)
    return out

end Theseus.Framework.Buffer.Discovery
