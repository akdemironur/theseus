import Theseus.Framework.DiscoverPost

/-! Synthetic checks of the projection interface only. Compare functions
    at all arguments by definitional equality and require closed terms. -/
namespace Projection
open Lean Meta Theseus Framework.Buffer Framework.Buffer.Discovery

private def scalar (xs : List Int) (k : Int) : Int := (xs.length : Int) - k
private def atPos (xs : List Int) (k : Int) (i : Nat) : Int := scalar xs k * (i : Int)
private def extra (xs : List Int) (k : Int) (i : Nat) := atPos xs (k + 2) i

private def tally (xs : List Int) (k : Int) : Int := xs.count k
private def twoEquations : Mutable.Post := fun xs k _ v =>
  v = .num ((xs.length : Int) - k) ∧ .num (tally xs k) = v

private def forward : Mutable.Post := fun xs k a v =>
  a = xs ∧ v = .num (scalar xs k) ∧ Mutable.Each a (fun j x => x = atPos xs k (j + 1))

private def backward : Mutable.Post := fun xs k a v =>
  Mutable.Each a (fun j x => atPos xs k (Nat.succ j) = x) ∧ .num (scalar xs k) = v

private def otherValue (v : Value) : Int := match v with | .num z => z | _ => 0

-- An invalid equation must neither leak a binder nor hide a later valid equation.
private def mixed : Mutable.Post := fun xs k a v =>
  v = .num (scalar xs (scalar a k)) ∧ .num (scalar xs k) = v ∧
  Mutable.Each a (fun j x => x = atPos xs k (j + 2)) ∧
  Mutable.Each a (fun j x => x = atPos xs k (j + 1)) ∧
  Mutable.Each a (fun j x => atPos xs (k + 2) (j + 1) = x)

private def wrongResult : Mutable.Post := fun xs k a v =>
  .num k = Value.num (scalar xs k) ∧ v = .num (scalar a k) ∧
  v = .num (scalar xs (otherValue v)) ∧ v = .num (scalar xs (scalar a k)) ∧
  v = .num k ∧ (True → v = .num (scalar xs k)) ∧
  (∃ w : Value, w = .num (scalar xs k))

private def wrongBinder : Mutable.Post := fun xs k a _ =>
  Mutable.Each a (fun j x => k = atPos xs x (j + 1)) ∧
  Mutable.Each a (fun j x => x = atPos xs x (j + 1)) ∧
  Mutable.Each a (fun j x => x = atPos xs (scalar a k) (j + 1)) ∧
  Mutable.Each a (fun j x => x = atPos xs (atPos xs k j) (j + 1)) ∧
  Mutable.Each a (fun _ x => x = atPos xs k (Nat.succ xs.length))

private def wrongOffset : Mutable.Post := fun xs k a _ =>
  Mutable.Each a (fun j x => x = atPos xs k j) ∧
  Mutable.Each a (fun j x => x = atPos xs k (j + 0)) ∧
  Mutable.Each a (fun j x => x = atPos xs k (j + 2)) ∧
  Mutable.Each a (fun j x => x = atPos xs k (j + xs.length))

private def expect (post : Name) (got : Array Lean.Expr) (wanted : List Name) : MetaM Unit := do
  unless got.size == wanted.length do
    throwError "{post} returned {got.size} candidates, expected {wanted.length}"
  for e in got, n in wanted do
    if e.hasMVar || e.hasFVar || e.hasLooseBVars then throwError "{post} leaked a binder"
    check e
    unless (← isDefEq (← inferType e) (← inferType (mkConst n))) && (← isDefEq e (mkConst n)) do
      throwError "{post} did not recover {n}"

private def shifted (post : Name) (count : Nat) (wanted : List Name) : MetaM Unit := do
  let points ← extractPost post
  unless points.size == count do throwError "{post} did not supply {count} point predicates"
  expect post (← shiftedResults points) wanted

run_meta do
  let s := Space.ofPlan { (default : Mutable.Flow.Plan) with len := "n", ret := some (.lit 0) }
  expect ``twoEquations (← extractReduction ``twoEquations) [``scalar]
  expect ``twoEquations (← extractReduction ``twoEquations (some s)) [``tally]
  -- The affine reader does not unfold user-defined functions.
  expect ``forward (← extractReduction ``forward (some s)) [``scalar]
  for post in [``forward, ``backward] do
    expect post (← extractReduction post) [``scalar]
    shifted post 1 [``atPos]
  expect ``wrongResult (← extractReduction ``wrongResult) []
  expect ``mixed (← extractReduction ``mixed) [``scalar]
  shifted ``wrongOffset 4 []
  shifted ``wrongBinder 5 []
  shifted ``mixed 3 [``atPos, ``extra]

end Projection
