import Imported
import Theseus.Framework.MutableInfer
import Theseus.Framework.Inspect

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

def selected := cpp_select% (definition program symbol)
def allowed (xs : List Int) (_ : Int) :=
  xs.length ≤ 2147483647 ∧ Mutable.Elements xs (fun v => 0 ≤ v ∧ v ≤ 2)
def writes := allCells
def post : Mutable.Post := fun xs _ a v => v = .unit ∧ a.Perm xs ∧ a.Pairwise (· ≤ ·)
def layout : Scalar.Layout Int := Scalar.layoutOf selected fun a n _ => [.ptr a, .int n]

def Claim (p : Program) : Prop :=
  Mutable.Contract p symbol layout allowed 6
    (fun xs k a v => outside writes xs k a ∧ post xs k a v)

-- The array plus lo, mid, hi and the signed temporary.
abbrev State := List Int × Nat × Nat × Nat × Int

def inv (xs a : List Int) (lo mid hi : Nat) :=
  a.Perm xs ∧ lo ≤ mid ∧ mid ≤ hi ∧ hi ≤ a.length ∧
  Each a (fun i v => (i < lo → v = 0) ∧
    (lo ≤ i → i < mid → v = 1) ∧ (hi ≤ i → v = 2))

def inferred (xs : List Int) (key : Int) : Loop State where
  valid s := s.1.length = xs.length ∧ outside writes xs key s.1 ∧
    inv xs s.1 s.2.1 s.2.2.1 s.2.2.2.1
  slots _ := 6
  locals s := [s.2.2.2.2, ↑s.2.2.2.1, ↑s.2.2.1, ↑s.2.1, ↑xs.length]
  data s := s.1
  rank s := s.2.2.2.1 - s.2.2.1

def swap (a : List Int) (i j : Nat) := (a.set i (cell a j)).set j (cell a i)

def Exchange : Prop := ∀ (a xs : List Int) i j,
  a.Perm xs → i < a.length → j < a.length → (swap a i j).Perm xs

def Red : Prop := ∀ xs a lo mid hi, allowed xs 0 → inv xs a lo mid hi →
  mid < hi → cell a mid < 1 → inv xs (swap a lo mid) (lo + 1) (mid + 1) hi

def White : Prop := ∀ xs a lo mid hi, allowed xs 0 → inv xs a lo mid hi →
  mid < hi → ¬ cell a mid < 1 → cell a mid < 2 → inv xs a lo (mid + 1) hi

def Blue : Prop := ∀ xs a lo mid hi, allowed xs 0 → inv xs a lo mid hi →
  mid < hi → ¬ cell a mid < 1 → ¬ cell a mid < 2 → inv xs (swap a (hi - 1) mid) lo mid (hi - 1)

theorem nonempty : allowed [2, 1, 0] 0 := by
  simp [allowed, Mutable.Elements] <;> omega

-- Sortedness alone does not preserve the input multiset.
theorem Audit.loses : ([0, 0] : List Int).Pairwise (· ≤ ·) ∧
    ¬ ([0, 0] : List Int).Perm [2, 1] := by
  constructor
  · simp
  · intro h
    have := h.mem_iff.mp (by decide : (0 : Int) ∈ [0, 0])
    simp at this

end App
