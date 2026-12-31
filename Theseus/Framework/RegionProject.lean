import Theseus.Framework.Discover

/-! Project list equations from the elaborated contract. Each candidate must
    still be established by the loop proof, including the original equality
    and all length or index obligations at the exit. -/
namespace Theseus.Framework.Buffer.Discovery.Region
open Lean Meta

structure Projection where
  perm : Bool := false
  point : Array Lean.Expr := #[]
  slice : Array Lean.Expr := #[]
  deriving Inhabited

private abbrev Point := List Int → Int → List Int → Nat → Int → Prop
private abbrev Slice := List Int → Int → List Int → Nat → Prop

private def leaves : Lean.Expr → List Lean.Expr → List Lean.Expr
  | .mdata _ t, acc => leaves t acc
  | .app (.app (.const ``And _) l) r, acc => leaves l (leaves r acc)
  | t, acc => t :: acc

private def binds (ret num e : Lean.Expr) : MetaM Bool := do
  let some (_,l,r) := e.eq? | return false
  if l.consumeMData == ret then isDefEq r num
  else if r.consumeMData == ret then isDefEq l num
  else return false

private def closed (e : Lean.Expr) (ty : Name) : MetaM Bool := do
  if e.hasFVar || e.hasLooseBVars || e.hasMVar then return false
  check e
  unless ← isDefEq (← inferType e) (mkConst ty) do
    throwError "invalid region projection type"
  return true

/-- A whole-list equality proposes a read at an arbitrary index. In
    particular, the observed expression must be independent of the output,
    the returned value and any existential binder. -/
private def point? (xs key a rhs : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if rhs.containsFVar a.fvarId! then return none
  withLocalDeclD `i (mkConst ``Nat) fun i =>
    withLocalDeclD `v (mkConst ``Int) fun v => do
      let atIndex := mkApp2 (mkConst ``Mutable.cell) rhs i
      let goal ← mkEq v atIndex
      let candidate ← mkLambdaFVars #[xs,key,a,i,v] goal
      unless ← closed candidate ``Point do return none
      unless ← isDefEq (candidate.beta #[xs,key,a,i,v]) goal do
        throwError "point projection does not recover the read"
      return some candidate

/-- Keep the equation as a function of the returned boundary. When only
    one side mentions the output list, put that side on the left. -/
private def slice? (xs key a w e l r : Lean.Expr) : MetaM (Option Lean.Expr) := do
  unless [xs,a,w].all (fun x => e.containsFVar x.fvarId!) do return none
  let flip := !l.containsFVar a.fvarId!
  let goal ← if flip then mkEq r l else pure e
  let args := #[xs,key,a,w]
  let candidate ← mkLambdaFVars args goal
  unless ← closed candidate ``Slice do return none
  let some (_,u,v) := (candidate.beta args).eq? | throwError "expected a list equality"
  let original ← if flip then mkEq v u else mkEq u v
  unless ← isDefEq original e do throwError "slice projection does not recover the equality"
  return some candidate

private def collect (xs key a : Lean.Expr) (w : Option Lean.Expr) (e : Lean.Expr)
    (out : Projection) : MetaM Projection := do
  if e.isAppOfArity ``List.Perm 3 && e.appFn!.appArg!.consumeMData == a &&
      e.appArg!.consumeMData == xs then
    return {out with perm := true}
  let some (ty,l,r) := e.eq? | return out
  unless ← isDefEq ty (← inferType a) do return out
  let l := l.consumeMData
  let r := r.consumeMData
  if l == a || r == a then
    if let some pt ← point? xs key a (if l == a then r else l) then
      return {out with point := out.point.push pt}
  if let some t := w then
    if let some sl ← slice? xs key a t e l r then
      return {out with slice := out.slice.push sl}
  return out

private def witness (xs key a ret e : Lean.Expr) (out : Projection) : MetaM Projection := do
  unless ← isDefEq e.appFn!.appArg! (mkConst ``Nat) do return out
  withLocalDeclD `w (mkConst ``Nat) fun w => do
    let parts := leaves (e.appArg!.beta #[w]) []
    let num := mkApp (mkConst ``Theseus.Value.num) (mkApp (mkConst ``Int.ofNat) w)
    check num
    unless ← parts.anyM (binds ret num) do return out
    let mut result := out
    for part in parts do
      result ← collect xs key a (some w) part result
    return result

/-- Visit direct conjuncts once in declaration order. A single existential
    is opened only when its own Nat binder is tied to the return value
    by a direct equality. No other logical connective is traversed. -/
def project (post : Lean.Name) : Lean.MetaM Projection := do
  let .defnInfo d ← getConstInfo post | throwError "expected a postcondition definition"
  unless d.levelParams.isEmpty && (← isDefEq d.type (mkConst ``Mutable.Post)) do
    throwError "expected a definition of type Mutable.Post"
  forallBoundedTelescope d.type (some 4) fun args _ => do
    let #[xs,key,a,ret] := args | throwError "postcondition must have four parameters"
    let body ← zetaReduce (d.value.betaRev args.reverse (useZeta := true)) (zetaDelta := false)
    let mut out : Projection := {}
    for e in leaves body [] do
      out ← if e.isAppOfArity ``Exists 2 then witness xs key a ret e out
        else collect xs key a none e out
    return out

end Theseus.Framework.Buffer.Discovery.Region
