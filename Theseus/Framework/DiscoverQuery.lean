import Theseus.Framework.DiscoverSpace
import Theseus.Framework.DiscoverCut
import Lean

/-! Read the linear fragment of the actual contract. The result vocabulary
    includes the selected return expression, or an explicitly bound witness
    for that result. Other propositions stay in the final theorem. -/
namespace Theseus.Framework.Buffer.Discovery

open Linear Lean Meta

structure Query where
  domain : List Form
  result : List Form
  permutation : Bool
  deriving Inhabited

private structure Inputs where
  space : Space
  xs : Lean.Expr
  key : Lean.Expr
  current : Option Lean.Expr := none
  answer : Option Lean.Expr := none
  witness : Option Lean.Expr := none
  cut : Option Lean.Expr := none

/-- The optional coordinate belongs to one predicate on the input.
    Rebind it to the current array and scalar parameters. -/
def Space.boundCut? (s : Space) (post : Name) (xs key : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  unless s.observed do return none
  let some obs ← cut? post | throwError "missing or ambiguous ordered observation"
  return some (obs.beta #[xs,key]).consumeMData

private def atom (c : Inputs) (e : Lean.Expr) : Option Form := do
  let s := c.space
  let args := s.plan.scalarIds
  if args.length ≤ 1 && e == c.key then return s.axis 1
  if args.length > 1 && e.isApp && e.appFn!.consumeMData == c.key then
    let idx := e.appArg!.consumeMData
    guard (idx.isAppOfArity ``OfNat.ofNat 3)
    let j ← idx.appFn!.appArg!.rawNatLit?
    let id ← args[j]?
    return ← s.affine (.var id)
  if e.isApp && e.isAppOf ``List.length && (e.appArg! == c.xs || some e.appArg! == c.current) then
    return s.axis 0
  if some e == c.answer || some e == c.witness then return ← s.affine (← s.plan.ret)
  if s.observed && some e == c.cut then return s.axis s.ids.length
  if e.isAppOfArity ``OfNat.ofNat 3 then return s.lit (Int.ofNat (← e.appFn!.appArg!.rawNatLit?))
  none

private def numeric (c : Inputs) (e : Lean.Expr) : Option Form :=
  match e with
  | .mdata _ inner => numeric c inner
  | .app fn right => do
      if let some a := atom c e then return a
      if e.isAppOf ``Neg.neg then return (← numeric c right).mul (-1)
      if e.isAppOf ``Nat.cast || e.isAppOf ``NatCast.natCast || e.isAppOf ``Int.ofNat ||
          e.isAppOf ``Value.num then
        return ← numeric c right
      if e.isAppOf ``HAdd.hAdd || e.isAppOf ``HSub.hSub || e.isAppOf ``HMul.hMul then
        match fn with
        | .app _ left =>
            let a ← numeric c left
            let b ← numeric c right
            if e.isAppOf ``HAdd.hAdd then return a.plus b
            if e.isAppOf ``HSub.hSub then
              let some ty := e.getAppArgs[2]? | none
              if ty.isConstOf ``Int then return a.minus b
            if e.isAppOf ``HMul.hMul then
              if a.closed then return b.mul a.bias
              if b.closed then return a.mul b.bias
            none
        | _ => none
      else none
  | _ => atom c e
termination_by structural e

private def combine (c : Inputs) (e : Lean.Expr) : List Form := Id.run do
  unless e.isAppOf ``LE.le || e.isAppOf ``GE.ge || e.isAppOf ``LT.lt ||
    e.isAppOf ``GT.gt || e.isAppOf ``Eq do return []
  let some l := numeric c e.appFn!.appArg! | return []
  let some r := numeric c e.appArg! | return []
  if e.isAppOf ``LE.le then return [l.minus r]
  if e.isAppOf ``GE.ge then return [r.minus l]
  if e.isAppOf ``LT.lt then return [(l.minus r).offset 1]
  if e.isAppOf ``GT.gt then return [(r.minus l).offset 1]
  return [l.minus r, r.minus l]

/-- Ask about this leaf with its own binders. A linear sibling says
nothing about whether the current equation still needs a slice. -/
def Space.projects (s : Space) (xs key current answer leaf : Lean.Expr)
    (cut : Option Lean.Expr := none) : Bool :=
  !(combine {space := s, xs, key, current := some current, answer := some answer, cut} leaf).isEmpty

private def leaves : Lean.Expr → List Lean.Expr
  | .mdata _ e => leaves e
  | .app (.app (.const ``And _) l) r => leaves l ++ leaves r
  | e => [e]

/-- Open one natural witness only when the same conjunction binds its
numeric value to this return. Do not combine evidence across existentials,
implications or disjunctions. Keep the witness local to the callback. -/
def withResultWitness {α : Type} (ret leaf : Lean.Expr) (fallback : α)
    (visit : Lean.Expr → List Lean.Expr → MetaM α) : MetaM α := do
  unless leaf.isAppOfArity ``Exists 2 do return fallback
  unless ← isDefEq leaf.appFn!.appArg! (mkConst ``Nat) do return fallback
  withLocalDeclD `witness (mkConst ``Nat) fun t => do
    let parts := leaves (leaf.appArg!.beta #[t])
    let num ← mkAppM ``Value.num #[← mkAppM ``Int.ofNat #[t]]
    for part in parts do
      unless part.isAppOfArity ``Eq 3 do continue
      let lhs := part.appFn!.appArg!.consumeMData
      let rhs := part.appArg!.consumeMData
      if (lhs == ret && (← isDefEq rhs num)) || (rhs == ret && (← isDefEq lhs num)) then
        return ← visit t parts
    return fallback

private def conclusion (c : Inputs) (e : Lean.Expr) : MetaM (List Form) := do
  unless e.isAppOf ``Exists do return combine c e
  let some ret := c.answer | return []
  withResultWitness ret e [] fun t parts =>
    pure (parts.flatMap (combine {c with witness := some t}))

private def readDecl (name : Name) : MetaM Lean.Expr := do
  let .defnInfo ci ← getConstInfo name | throwError "expected a contract definition"
  return ci.value

def readQuery (s : Space) (allowed post : Name) : MetaM Query := do
  let pre ← readDecl allowed
  let result ← readDecl post
  lambdaTelescope result fun args body => do
    let #[xs,k,a,v] := args | throwError "expected four contract binders"
    let cut ← s.boundCut? post xs k
    let c : Inputs := {space := s, xs, key := k, current := some a, answer := some v, cut}
    let observation := s.axis s.ids.length
    let facts := if s.observed then [observation.mul (-1),observation.minus (s.axis 0)] else []
    let domain := facts ++ (leaves (pre.beta #[xs,k])).flatMap (combine c)
    let mut goals := []
    let mut perm := false
    for h in leaves body do
      goals := goals ++ (← conclusion c h)
      if h.isAppOf ``List.Perm && h.appArg! == xs && h.appFn!.appArg! == a then perm := true
    return ⟨domain,(goals.filter (!·.closed)).eraseDups,perm⟩

end Theseus.Framework.Buffer.Discovery
