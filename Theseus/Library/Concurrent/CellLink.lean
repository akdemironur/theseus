import Theseus.Library.Concurrent.CellBody
import Theseus.Library.Concurrent.CellClient
import Theseus.Library.Concurrent.CellProgram

/-! Instantiate the open client with the real increment and wrapper. -/
namespace Theseus.Library.Concurrent.Cell

def position (row col : Nat) := s!"examples/library/cell.cpp:{row}:{col}"
def config := source position 0

theorem entry : Entry program position 0 := by
  constructor
  · rfl
  · rfl
  · constructor <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · rfl
  · rfl

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : Verified program config (model 0) resources (post 0) :=
  verify entry (by unfold Logic.Fits; decide) (implementation linked)

theorem changed_initial (n : Int) (ne : n ≠ 0) : ¬ Entry program position n := by
  intro bad
  have eq := Option.some.inj (bad.declaration.symm.trans entry.declaration)
  simp [mainFn,source,Logic.Indexed.Automatic.Site.localInt] at eq
  exact ne eq

theorem saturated (x : Int) (near : 2147483646 ≤ x) (ok : Logic.Fits x) :
    next (next x) = 2147483647 := by
  unfold Logic.Fits at ok
  have eq : x = 2147483646 ∨ x = 2147483647 := by omega
  rcases eq with rfl | rfl <;> rfl

theorem reject_overflow : ¬ post 2147483646 [] (2147483646 + 2) := by
  unfold post
  decide

end Theseus.Library.Concurrent.Cell
