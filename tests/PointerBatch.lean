import Theseus.Library.Dynamic.PointerBatch

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Dynamic.PointerArray

variable {m : Memory} {j : Nat} {b : Block} {t : Ty} {xs : List Addr}

-- Every in-bounds pointer cell is covered. The one-past address carries
-- no cell permission, including when the allocation is empty.
example (i : Nat) : cellKey ⟨j,i⟩ ∈ (batch j t xs).map Prod.fst ↔ i < xs.length := by
  simp [batch.key,cellKey,ownerKey]

example : cellKey ⟨j,xs.length⟩ ∉ (batch j t xs).map Prod.fst := by
  simp [batch.key,cellKey,ownerKey]

-- An empty allocation has an owner with no cells.
example : (batch j t []).map Prod.fst = [ownerKey j] := rfl

-- Ticket round trip preserves the entire logical array.
example (h : Table m j t b xs) (rt : m.constantFloor = none) : ∃ b, Table m j t b xs :=
  batch.read ⟨rt,b,h.allocated.present,h.plain⟩ (fun _ _ mem => batch.valid h mem)
