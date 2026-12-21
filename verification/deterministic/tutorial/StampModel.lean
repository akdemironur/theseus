import Theseus.Framework.InvokePlan

namespace Stamp
open Theseus.Framework Invoke

/-- The first j cells are untouched. The rest have already been stamped. -/
def window (mark : Int) (xs : List Int) (j : Nat) :=
  xs.take j ++ (xs.drop j).map (fun _ => mark)

theorem asSuffix (v : Int) (xs : List Int) (j : Nat) :
    window v xs j = (suffix v).image xs j := by
  simp only [window, List.map_const', List.length_drop, suffix]

def model (v : Int) : Countdown where
  image := window v
  point _ _ := v
  result xs := List.replicate xs.length v
  start xs := (asSuffix v xs _).trans ((suffix v).start xs)
  width xs j := by rw [asSuffix]; exact (suffix v).width xs j
  step xs j bound := by rw [asSuffix, asSuffix]; exact (suffix v).step xs j bound
  finish xs := (asSuffix v xs _).trans ((suffix v).finish xs)

/-- One input refutes the claim that the actual store maintains sevens. -/
theorem broken : ¬ (∀ (xs : List Int) (j : Nat), j + 1 ≤ xs.length →
    (window 7 xs (j+1)).set j 6 = window 7 xs j) := by
  intro claim
  exact (by decide : ([6] : List Int) ≠ [7]) (claim [4] 0 (by decide))

end Stamp
