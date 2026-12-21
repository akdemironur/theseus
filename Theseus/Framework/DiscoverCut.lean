import Theseus.Framework.MutableInfer

/-! Project an immutable list partition from a direct return equality.
    Its bound and its relation to a comparison are separate proof obligations. -/
namespace Theseus.Framework.Buffer.Discovery

open Lean Meta

private abbrev Observation := List Int → Int → Nat

private def observation? (args : Array Lean.Expr) (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  unless e.isAppOfArity ``Eq 3 && e.appFn!.appArg!.consumeMData == args[3]! do return none
  let rhs := e.appArg!.consumeMData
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
  unless ← isDefEq (← inferType obs) (mkConst ``Observation) do return none
  return some obs

/-- Inspect only the conjunction tree at the top of a concrete postcondition.
    Return a closed function of the original list and key. Reject conflicting
    candidates and any use of the final array or result in the predicate. -/
def cut? (post : Lean.Name) : MetaM (Option Lean.Expr) := do
  let some (.defnInfo info) := (← getEnv).find? post | return none
  unless info.levelParams.isEmpty && (← isDefEq info.type (mkConst ``Mutable.Post)) do return none
  lambdaTelescope info.value fun args body => do
    unless args.size == 4 do return none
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

macro "discovery_cut_bound " obs:ident : tactic =>
  `(tactic| (intros; unfold $obs; exact List.findIdx_le_length))

theorem cutAlign {xs a : List Int} {p : Int → Bool} {i : Nat} {Q : Prop}
    (same : a = xs) (ordered : xs.Pairwise (· ≤ ·)) (inside : i < xs.length)
    (rising : ∀ x y : Int, x ≤ y → p x = true → p y = true)
    (comparison : p (Mutable.cell a i) = false ↔ Q) :
    i < xs.findIdx p ↔ Q := by
  have read : Mutable.cell a i = xs[i] := by
    rw [same, Mutable.cell, List.getElem?_eq_getElem inside]
    rfl
  rw [← Scalar.partitionAt p xs ordered rising i inside, ← read]
  exact comparison

macro "discovery_cut_align " same:term:arg ordered:term:arg inside:term:arg : tactic =>
  `(tactic| (
    apply cutAlign $same $ordered $inside
    · simp only [decide_eq_true_eq] <;> intros <;> omega
    · simp only [decide_eq_false_iff_not] <;> omega))

end Theseus.Framework.Buffer.Discovery
