import Theseus.Framework.DiscoverPost

/-! Check the projection independently of any program or provider.
A single observation coordinate must keep the same predicate on every leaf.
The result still has to be proved in full. -/
namespace CutBinding
open Lean Meta Theseus Framework.Buffer Framework.Buffer.Discovery

private def ascending (xs : List Int) (key : Int) : Nat :=
  xs.findIdx (fun v => decide (key ≤ v))

private def strict (xs : List Int) (key : Int) : Nat :=
  xs.findIdx (fun v => decide (key < v))

private def left : Mutable.Post := fun xs k a v =>
  a = xs ∧ v = .num (xs.findIdx (fun t => decide (k ≤ t)))

private def right : Mutable.Post := fun xs k a v =>
  .num (xs.findIdx (fun u => decide (k ≤ u))) = v ∧ a = xs

private def directCast : Mutable.Post := fun xs k _ v =>
  .num (NatCast.natCast (xs.findIdx (fun x => decide (k ≤ x)))) = v

private def rightStrict : Mutable.Post := fun xs k a v =>
  a = xs ∧ .num (xs.findIdx (fun t => decide (k < t))) = v

private def repeated : Mutable.Post := fun xs k _ v =>
  v = .num (xs.findIdx (fun a => decide (k ≤ a))) ∧
  .num (xs.findIdx (fun b => decide (k ≤ b))) = v

private def conflict : Mutable.Post := fun xs k _ v =>
  v = .num (xs.findIdx (fun x => decide (k ≤ x))) ∧
  .num (xs.findIdx (fun x => decide (k < x))) = v

private def reads (v : Value) := match v with | .num n => n | _ => (0 : Int)

private def otherValue : Mutable.Post := fun xs k _ _ =>
  .num (xs.findIdx (fun x => decide (k ≤ x))) = Value.num 0

private def finalArray : Mutable.Post := fun _ k a v =>
  .num (a.findIdx (fun x => decide (k ≤ x))) = v

private def finalKey : Mutable.Post := fun xs _ a v =>
  .num (xs.findIdx (fun x => decide ((a.length : Int) ≤ x))) = v

private def recursiveKey : Mutable.Post := fun xs _ _ v =>
  v = .num (xs.findIdx (fun x => decide (reads v ≤ x)))

private def nested : Mutable.Post := fun xs k _ v =>
  True → .num (xs.findIdx (fun x => decide (k ≤ x))) = v

private def shadowed : Mutable.Post := fun xs k _ v =>
  v = .unit ∧ ∃ v : Value, .num (xs.findIdx (fun x => decide (k ≤ x))) = v

private def mixed : Mutable.Post := fun xs k _ v =>
  .num (xs.findIdx (fun x => decide (k ≤ x))) = v ∧
  v = .num ((xs.findIdx (fun x => decide (k < x)) : Int) + 1)

private def extra (xs : List Int) (k : Int) : Int := ↑(strict xs k) + 1

private def unrestricted (_xs : List Int) (_k : Int) := True
private def related (a : List Int) (b : Int) := a.findIdx (fun y => decide (b ≤ y)) = a.length
private def foreignCut (a : List Int) (b : Int) := a.findIdx (fun y => decide (b < y)) = a.length
private def foreignKey (a : List Int) (b : Int) := a.findIdx (fun y => decide (b + 1 ≤ y)) = a.length

private def expect (n other : Name) : MetaM Unit := do
  let some f ← cut? n | throwError "missing observation for {n}"
  if f.hasFVar || f.hasMVar || f.hasLooseBVars then throwError "open observation for {n}"
  check f
  unless ← isDefEq f (mkConst other) do throwError "wrong observation for {n}"

run_meta do
  for p in [``left, ``right, ``repeated, ``mixed] do expect p ``ascending
  expect ``rightStrict ``strict
  for p in [``otherValue, ``finalArray, ``finalKey, ``recursiveKey, ``nested, ``shadowed, ``conflict] do
    if (← cut? p).isSome then throwError "spurious cut for {p}"
  let p := { (default : Mutable.Flow.Plan) with
    len := "n", locals := [("cursor", .lit 0)], ret := some (.var "cursor") }
  let s := { Space.ofPlan p with observed := true }
  let o := s.axis 3
  let result := s.axis 2
  let size := s.axis 0
  let bounds := [o.mul (-1),o.minus size]
  let forward := [result.minus o, o.minus result]
  for pre in [``unrestricted, ``foreignCut, ``foreignKey] do
    let q ← readQuery s pre ``left
    unless q.domain == bounds && q.result == forward do
      throwError "foreign cut in the query for {pre}"
  let matching ← readQuery s ``related ``right
  unless matching.domain == bounds ++ [o.minus size,size.minus o] &&
    matching.result == forward.reverse do throwError "the same cut was not recovered"
  let cast ← readQuery s ``related ``directCast
  unless cast.domain == matching.domain && cast.result == matching.result do
    throwError "explicit NatCast changed the projection"
  let q ← readQuery s ``foreignCut ``mixed
  unless q.domain == bounds && q.result == forward.reverse do
    throwError "foreign predicate in a numeric sibling"
  for p in [``left, ``right, ``repeated] do
    unless (← extractReduction p (some s)).isEmpty do throwError "duplicate reduction for {p}"
  let #[f] ← extractReduction ``mixed (some s) | throwError "lost independent reduction"
  unless ← isDefEq f (mkConst ``extra) do throwError "wrong independent reduction"
  let active ← try
      let _ ← readQuery s ``unrestricted ``conflict
      pure true
    catch _ => pure false
  if active then throwError "conflicting cut accepted as active"
  let off := {s with observed := false}
  let q ← readQuery off ``related ``left
  unless q.domain.isEmpty && q.result.isEmpty do throwError "inactive coordinate used"

example : ascending [7,7] 7 = 0 ∧ strict [7,7] 7 = 2 := by decide

end CutBinding
