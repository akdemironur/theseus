import TaskRed
import TaskWhite
import TaskBlue
import Theseus.Interface.Decision

/-! Replace the original Exchange provider with an interface synthesized
from two guard obligations. The existing Red, Blue and final C++ proof
are compiled unchanged. -/
namespace TaskResults
open Theseus.Interface Theseus.Framework.Buffer.Mutable

def site (reveal same : Bool) : Key :=
  (0, if reveal then [same.toNat] else [])

/-- True selects a coincident-index rule, false a distinct-index rule. -/
def guard (reveal same : Bool) : Condition :=
  .ask (site reveal same) (.lit same) (.lit (!same))

def obligations (reveal : Bool) :=
  Condition.both (guard reveal true) (guard reveal false)

theorem hidden : ¬ ∃ d, (obligations false).eval d = true := by
  rw [← Condition.exactSearch]
  decide +kernel

theorem chosen : ∃ d, (obligations true).eval d = true :=
  (Condition.exactSearch _).mp (by decide +kernel)

private theorem pick (d : Strategy) (ok : (obligations true).eval d = true) (same : Bool) :
    d (site true same) = same := by
  cases same <;> simp [obligations,guard,Condition.eval] at ok <;> simp_all

-- The contract of each rule requires the indicated relationship. No
-- additional assumptions on the array elements or permutation are needed.
private theorem selfSwap {a xs : List Int} {i j : Nat}
    (h : a.Perm xs) (hi : i < a.length) (same : i = j) :
    (App.swap a i j).Perm xs := by
  subst j
  simpa [App.swap, cell, List.getElem?_eq_getElem hi] using h

private theorem separate {a xs : List Int} {i j : Nat}
    (h : a.Perm xs) (hi : i < a.length) (hj : j < a.length) (_ : i ≠ j) :
    (App.swap a i j).Perm xs := exchange h hi hj

theorem Exchange : App.Exchange := by
  obtain ⟨d,ok⟩ := chosen
  intro a xs i j perm hi hj
  have picks := pick d ok (decide (i = j))
  cases b : d (site true (decide (i = j))) <;> rw [b] at picks
  · exact separate perm hi hj (by simpa using picks.symm)
  · exact selfSwap perm hi (by simpa using picks.symm)

-- The original parametric exchange theorem supports both cases without
-- exposing the relationship. The lower bound is specific to the two guards.
theorem unguarded : App.Exchange := fun _ _ _ _ perm hi hj => exchange perm hi hj

theorem Red : App.Red := Answers.Red Exchange
theorem White : App.White := Answers.White
theorem Blue : App.Blue := Answers.Blue Exchange

#print axioms hidden
#print axioms Exchange
end TaskResults
