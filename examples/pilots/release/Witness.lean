import Spec
import Theseus.Library.Dynamic.New

namespace App.Witness
open Theseus

def self : Addr := ⟨1, 0⟩
def ptr : Addr := ⟨2, 0⟩

def header (field : Addr) : Block :=
  {storage := .auto, size := 1, ty := some (.record "UniqueInt"), fill := .uninit,
   cells := ∅, recordBytes := 8, fields := [⟨ptrKey, false, some field, 0⟩]}

def member (root : Nat) (value : Addr) : Block :=
  {storage := .member, size := 1, ty := some (.ptr .int), position := some (root, 0),
   cells := (∅ : Std.TreeMap Nat Value).insert 0 (.ptr value), fill := .uninit}

def allocation : Contents → Block
  | .initialized x => Library.Dynamic.scalar x
  | .uninitialized => Library.Dynamic.uninit false 1

def holding (x : Option Contents) : Holding := x.map (3, ·)

-- A second object has its own, unrelated ptr field in block 5.
def caller (x : Option Contents) : Memory :=
  {blocks := #[none, some (header ptr), some (member 1 (oldPointer (holding x))),
    x.map allocation, some (header ⟨5, 0⟩), some (member 4 .null)]}

theorem valid (x : Option Contents) : ready self ptr (holding x) (caller x) := by
  refine ⟨rfl, by change 6 + 2 ≤ 2^31; decide, ?_, header ptr,
    member 1 (oldPointer (holding x)), _, by decide, rfl, Nat.zero_lt_one,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl, Nat.zero_lt_one, rfl, rfl, rfl⟩
  cases x with
  | none => trivial
  | some x =>
    cases x <;> exact ⟨_, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem allInputs (x : Option Contents) :
    ∃ a ptr q m, q.map Prod.snd = x ∧ ready a ptr q m :=
  ⟨_, _, _, _, by cases x <;> rfl, valid x⟩

end App.Witness
