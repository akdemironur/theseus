import Std

/-! A receipt concerns an individual measured transition, with actual
spending distinct from an amortized allowance. Composition checks the
endpoints. No potential establishes room for the next source call. -/
namespace Theseus.Framework.Potential

structure Receipt (α ρ : Type) where
  start : α
  finish : α
  reply : ρ
  spent : Nat
  allowance : Nat
  deriving Repr, DecidableEq

variable {α ρ : Type} {φ : α → Nat} {r : Receipt α ρ}
  {rs ts : List (Receipt α ρ)} {x y z : α}

def Paid (φ : α → Nat) (r : Receipt α ρ) :=
  r.spent + φ r.finish ≤ r.allowance + φ r.start

theorem unchanged (same : r.finish = r.start) :
    Paid φ r ↔ r.spent ≤ r.allowance := by
  unfold Paid
  rw [same,Nat.add_le_add_iff_right]

def spent (rs : List (Receipt α ρ)) := (rs.map Receipt.spent).sum
def allowance (rs : List (Receipt α ρ)) := (rs.map Receipt.allowance).sum

inductive Path (φ : α → Nat) : α → List (Receipt α ρ) → α → Prop
  | nil (x : α) : Path φ x [] x
  | cons {r : Receipt α ρ} {rs : List (Receipt α ρ)} {z : α} : Paid φ r → Path φ r.finish rs z → Path φ r.start (r :: rs) z

theorem Path.prepend (same : x = r.start) (step : Paid φ r)
    (tail : Path φ r.finish rs y) : Path φ x (r :: rs) y :=
  same.symm ▸ Path.cons step tail

theorem Path.tail (path : Path φ x (r :: rs) y) : Path φ r.finish rs y := by
  cases path
  assumption

theorem Path.append (left : Path φ x rs y) (right : Path φ y ts z) :
    Path φ x (rs ++ ts) z := by
  induction left with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

theorem Path.telescope (path : Path φ x rs y) :
    spent rs + φ y ≤ allowance rs + φ x := by
  induction path with
  | nil => exact Nat.le_refl _
  | cons step _ ih =>
    simp only [spent,allowance,List.map_cons,List.sum_cons,Paid] at *
    omega

theorem Path.bound (path : Path φ x rs y) : spent rs ≤ allowance rs + φ x :=
  Nat.le_trans (Nat.le_add_right ..) path.telescope

theorem Path.starts (path : Path φ x (r :: rs) y) : x = r.start := by
  cases path
  rfl

/-- Enumerate pairs in lexicographic order, including zero and both
endpoints. Checking a Boolean test is separate from proving that the
test suffices for every operation in the domain. -/
def candidates (max : Nat) : List (Nat × Nat) :=
  (List.range (max+1)).flatMap fun a => (List.range (max+1)).map fun b => (a,b)

def search (max : Nat) (test : Nat × Nat → Bool) :=
  (candidates max).find? test

theorem found {test : Nat × Nat → Bool} {max a b : Nat}
    (h : search max test = some (a,b)) :
    a ≤ max ∧ b ≤ max ∧ test (a,b) = true := by
  have mem : (a,b) ∈ candidates max := List.mem_of_find?_eq_some h
  simp only [candidates,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq] at mem
  obtain ⟨_,lo,_,hi,rfl,rfl⟩ := mem
  exact ⟨by omega,by omega,List.find?_some h⟩

end Theseus.Framework.Potential
