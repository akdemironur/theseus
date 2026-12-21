import OwnedCover
import Theseus.Library.Unique.ProgramA

namespace TransferCheck
open Theseus AllocationTrace Library.Unique

/-- A single scalar allocation is reclaimed before the last live store vanishes. -/
def accepts : Cover.Test
  | [.acquire ⟨j,false,1⟩,.release t,.boundary []],.normal z =>
    decide (j ≠ 0 ∧ t = ⟨j,false,1⟩ ∧ z = 42)
  | _,_ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem closed : Cover.Tree programA accepts (initial programA) [] :=
  Cover.sound (n := 320) (by decide +kernel)

/-- Include faults, exceptional outcomes and histories of arbitrary shape in the quantifiers. -/
theorem allHistories {w : List Event} {o : Outcome}
    (h : Projection programA .all (initial programA) w (.final o)) :
    o = .normal 42 ∧ ∃ j, j ≠ 0 ∧ w =
      [.acquire ⟨j,false,1⟩,.release ⟨j,false,1⟩,.boundary []] := by
  have ok := closed.every h
  unfold accepts at ok
  split at ok
  · obtain ⟨nz,rfl,rfl⟩ := of_decide_eq_true ok
    exact ⟨rfl,_,nz,rfl⟩
  · contradiction

#print axioms closed
#print axioms allHistories
end TransferCheck
