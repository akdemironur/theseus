import Std

/-! Executable tests for a complete before/after buffer and a returned
    boundary. The caller chooses the predicate from the requirement. -/
namespace Theseus.Framework.Buffer.Mutable

/-- Keep exactly the matches in input order, preserving the old tail. -/
def matchesCompact (p : Int → Bool) (xs ys : List Int) (n : Nat) : Bool :=
  decide (ys.length = xs.length ∧ n ≤ xs.length ∧
    ys.take n = xs.filter p ∧ ys.drop n = xs.drop n)

/-- Accept any ordering on each side of the split, including duplicates. -/
def matchesSplit (p : Int → Bool) (xs ys : List Int) (n : Nat) : Bool :=
  decide (ys.length = xs.length ∧ n ≤ xs.length ∧ ys.Perm xs ∧
    (ys.take n).all p = true ∧ (ys.drop n).all (fun x => !p x) = true)

/-- Values visible to a caller observing either a return or a single cell.
    Partition sides are sets here, so checking every position separately
    does not establish preservation of multiplicities. -/
structure Observations where
  boundary : Option Nat
  values : Nat → List Int

namespace Observations

def exactCells (ys : List Int) (boundary : Option Nat := none) : Observations :=
  ⟨boundary, fun j => ys[j]?.toList⟩

def keyed (xs : List Int) (p : Int → Bool) (compact : Bool) : Observations :=
  let kept := xs.filter p
  let n := kept.length
  if compact then exactCells (kept ++ xs.drop n) (some n)
  else
    let left := kept.eraseDups
    let right := (xs.filter (!p ·)).eraseDups
    ⟨some n, fun j => if j < n then left else right⟩

def unkeyed (xs : List Int) (sort : Bool) : Observations :=
  exactCells (if sort then xs.mergeSort (fun x y => decide (x ≤ y)) else xs.reverse)

end Observations
end Theseus.Framework.Buffer.Mutable
