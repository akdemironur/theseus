import Theseus.Library.Queue.Frame

/-! Use only the public interface. Empty and full failures cannot change
the caller's blocks. The output argument retains its previous value. -/
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Queue

variable {s t : Site} {m out : Memory} {n : Nat} {xs : List Int} {a : Addr}

example (full : xs.length = n) (h : Changes m out 2 (pushWrites s n xs)) :
    ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? :=
  fun j lt => h.same j lt (fun writes => Nat.ne_of_lt writes.1 full)

example (h : Changes m out 1 (popWrites s a [])) :
    ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? :=
  fun j lt => h.same j lt (fun writes => writes.1 rfl)

example (old : Int) : popped [] old = old := rfl
example : pushes 1 [7] 9 = [7] := rfl
example : pushes 1 [7] 9 ≠ [9] := by decide

-- A single object cannot play the role of both disjoint receivers.
example : ¬ Apart s s := by
  intro h
  have inside : s.ownsBlock s.root := ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
  exact h _ inside inside

-- A reference argument does not allocate a by-value integer slot.
example (h : Changes m out 1 (popWrites s a xs)) : out.blocks.size ≠ m.blocks.size + 2 := by
  have := h.size
  omega
