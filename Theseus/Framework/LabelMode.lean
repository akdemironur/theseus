import Theseus.Framework.Sites

/-! Produce candidate site arguments from two lists of statement bodies.
Slow repeated reduction of string tables is kept out of the proof term.
Correctness still depends on checking the full instantiated definitions. -/
namespace Theseus.Framework.Sites
open Lean Meta Elab Term Tactic

abbrev Pairing := Part.Query (List (List String) × List (List String))

def compareSites (expected actual : List Stmt) : Pairing :=
  .ok (expected.map statement, actual.map statement)

private def readString : Nat → Lean.Expr → MetaM String
  | 0, s => throwError "site label expression too deep {s}"
  | k + 1, e => do
    let s ← whnf e
    if let .lit (.strVal str) := s then
      return str
    -- Imported labels are literals. Keys in a schema can also append a suffix.
    if let some bytes := s.getAppArgs[0]? then
      if bytes.isAppOfArity ``HAppend.hAppend 6 then
        let a := bytes.appFn!.appArg!
        let b := bytes.appArg!
        if a.isAppOf ``String.toByteArray && b.isAppOf ``String.toByteArray then
          return (← readString k a.appArg!) ++ (← readString k b.appArg!)
    throwError "expected a literal or concatenated site label, got {s}"

private def readLabels (e : Lean.Expr) : MetaM (List (List String)) :=
  ConfigEval.EvalExpr.evalListExpr (ConfigEval.EvalExpr.evalListExpr (readString 16)) e

elab "cpp_sites% " r:term:arg : term => withTransparency .all do
  let e ← instantiateMVars (← elabTermAndSynthesize r (some (mkConst ``Pairing)))
  let result ← whnf e
  if result.isAppOf ``Except.error then
    let parts ← ConfigEval.EvalExpr.evalListExpr (readString 16) result.appArg!
    throwErrorAt r "C++ position association failed, {String.intercalate " " parts}"
  unless result.isAppOf ``Except.ok do
    throwErrorAt r "expected a concrete site query"
  let pair ← whnf result.appArg!
  unless pair.isAppOf ``Prod.mk do
    throwErrorAt r "expected a pair of lists of site labels"
  let expected ← readLabels pair.appFn!.appArg!
  let actual ← readLabels pair.appArg!
  unless expected.length == actual.length do
    throwErrorAt r "expected {expected.length} bodies, imported {actual.length}"
  let mut table := []
  for keys in expected, labels in actual do
    match associate table keys labels with
    | .error reasons => throwErrorAt r "C++ site mismatch, {String.intercalate " " reasons}"
    | .ok t => table := t
  -- Drop redundant entries only after testing the full association.
  return toExpr (table.filter fun p => p.1 != p.2)

/-- Check a selection equation by kernel conversion. Report the first site
    of the imported body and keep the original equality on failure. -/
elab "cpp_match_definition" : tactic => withMainContext do
  let goal ← Tactic.getMainGoal
  if (← observing? (goal.refl)).isSome then
    Tactic.replaceMainGoal []
    return
  withTransparency .all do
    let some (_,lhs,_) := (← goal.getType).eq? | throwError "expected a definition lookup equation"
    let someFn ← whnf lhs
    unless someFn.isAppOf ``Option.some do
      throwError "no selected definition for {lhs}\n{goal}"
    let fn := someFn.appArg!
    unless ← isDefEq (← inferType fn) (mkConst ``Func) do
      throwError "selected declaration differs\n{goal}"
    let name ← whnf (← mkAppM ``Func.name #[fn])
    let body ← mkAppM ``Func.body #[fn]
    let sites ← whnf (← mkAppM ``statement #[body])
    let mut where_ := "no source site"
    if sites.isAppOf ``List.cons then
      where_ ← readString 16 sites.appFn!.appArg!
    throwError "imported definition {name} starting at {where_} differs\n{goal}"

end Theseus.Framework.Sites
