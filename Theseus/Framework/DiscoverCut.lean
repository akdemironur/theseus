import Theseus.Memory
import Lean

/-! Project an immutable list partition from a direct return equality.
    Its bound and its relation to a comparison are separate proof obligations. -/
namespace Theseus.Framework.Buffer.Discovery

open Lean Meta

private abbrev Observation (α : Type) := List Int → α → Nat
private abbrev Result (α : Type) := List Int → α → List Int → Value → Prop

private def observation? (args : Array Lean.Expr) (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some (_,l,r) := e.eq? | return none
  let ret := args[3]!
  let rhs ← if l.consumeMData == ret then pure r.consumeMData
    else if r.consumeMData == ret then pure l.consumeMData
    else return none
  unless rhs.isAppOfArity ``Value.num 1 do return none
  let cast := rhs.appArg!.consumeMData
  unless cast.isAppOf ``Nat.cast || cast.isAppOf ``NatCast.natCast || cast.isAppOf ``Int.ofNat do
    return none
  let idx := cast.appArg!.consumeMData
  unless idx.isAppOfArity ``List.findIdx 3 && idx.appArg!.consumeMData == args[0]! do return none
  let obs ← mkLambdaFVars #[args[0]!,args[1]!] idx
  if obs.hasFVar || obs.hasLooseBVars || obs.hasMVar then return none
  unless ← isDefEq cast (mkApp (mkConst ``Int.ofNat) idx) do return none
  unless ← isTypeCorrect obs do return none
  unless ← isDefEq (obs.beta #[args[0]!,args[1]!]) idx do return none
  unless ← isDefEq (← inferType obs) (mkApp (mkConst ``Observation) (← inferType args[1]!)) do return none
  return some obs

/-- Inspect only the conjunction tree at the top of a concrete postcondition.
    Match the actual return binder in either orientation. Return a closed
    function of the original list and key. Reject conflicting
    candidates and any use of the final array or result in the predicate. -/
def cut? (post : Lean.Name) : MetaM (Option Lean.Expr) := do
  let some (.defnInfo info) := (← getEnv).find? post | return none
  unless info.levelParams.isEmpty do return none
  lambdaTelescope info.value fun args body => do
    unless args.size == 4 do return none
    let keyTy ← inferType args[1]!
    if keyTy.hasFVar || keyTy.hasMVar || keyTy.hasLooseBVars then return none
    let ty := mkApp (mkConst ``Result) keyTy
    unless (← isTypeCorrect ty) && (← isDefEq info.type ty) do return none
    let mut found := none
    let mut todo := [body]
    while let head :: tail := todo do
      let e := head.consumeMData
      todo := tail
      if e.isAppOfArity ``And 2 then
        todo := e.appFn!.appArg! :: e.appArg! :: todo
      else if let some obs ← observation? args e then
        if let some old := found then
          unless old == obs do return none
        found := some obs
    return found

/-- All discovery front ends declare the same projection. Only a successful
    extraction enables the extra affine coordinate. -/
def declareCut (ns : Lean.Name) : MetaM Bool := do
  let some value ← cut? (ns ++ `result) | return false
  let name := ns ++ `observation
  let type ← inferType value
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .regular 1, safety := .safe })
  enableRealizationsForConst name
  return true

end Theseus.Framework.Buffer.Discovery
