import Theseus.Library.Concurrent.CellSyntax
import Theseus.Library.Concurrent.CellProgram

/-! Check the primitive calls independently of either the scheduler
witnesses or the increment implementation. -/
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

theorem changed_initial (n : Int) (ne : n ≠ 0) : ¬ Entry program position n := by
  intro bad
  have eq := Option.some.inj (bad.declaration.symm.trans entry.declaration)
  simp [mainFn,source,Logic.Indexed.Automatic.Site.localInt] at eq
  exact ne eq

end Theseus.Library.Concurrent.Cell
