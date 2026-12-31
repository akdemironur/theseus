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

end Theseus.Framework.Buffer.Mutable
