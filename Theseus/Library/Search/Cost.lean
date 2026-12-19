import Theseus.Library.Search.Model

/-! Exact number of private slots and a bound independent of the data. -/
namespace Theseus.Library.Search

def Mode.extra : Mode → Nat → Nat
  | .raw, _ => 0
  | .object, n => n

/-- Slots for two calls in inequality, a dereference if not at end,
and an increment only on a mismatch. -/
def tests (key : Int) : List Int → Nat
  | [] => 2
  | x :: xs => if x = key then 3 else 4 + tests key xs

theorem tests_bound (key : Int) (xs : List Int) : tests key xs ≤ 4 * xs.length + 3 := by
  induction xs with
  | nil => simp [tests]
  | cons x xs ih => rw [tests,List.length_cons]; split <;> omega

theorem tests_seek (key : Int) (xs : List Int) :
    tests key xs = 4 * seek key xs + (if seek key xs = xs.length then 2 else 3) := by
  induction xs with
  | nil => simp [tests,seek]
  | cons x xs ih =>
    by_cases h : x = key
    · simp [h,tests,seek]
    · simp only [tests,seek,h,↓reduceIte,List.length_cons,ih]
      split <;> split <;> omega

def Mode.width : Mode → Nat
  | .raw => 2
  | .object => 4

def Mode.slots (mode : Mode) (key : Int) (xs : List Int) :=
  mode.width + mode.extra (tests key xs)

def Mode.room (mode : Mode) (n : Nat) := mode.width + mode.extra (4*n + 3)

theorem Mode.slots_le (mode : Mode) (key : Int) (xs : List Int) :
    mode.slots key xs ≤ mode.room xs.length := by
  cases mode
  · exact Nat.le_refl _
  · exact Nat.add_le_add_left (tests_bound key xs) _

end Theseus.Library.Search
