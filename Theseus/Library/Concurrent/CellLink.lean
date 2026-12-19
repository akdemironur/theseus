import Theseus.Library.Concurrent.CellBody
import Theseus.Library.Concurrent.CellClient
import Theseus.Library.Concurrent.CellEntry

/-! Instantiate the open client with the real increment and wrapper. -/
namespace Theseus.Library.Concurrent.Cell

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : Verified program config (model 0) resources (post 0) :=
  verify entry (by unfold Logic.Fits; decide) (implementation linked)

theorem saturated (x : Int) (near : 2147483646 ≤ x) (ok : Logic.Fits x) :
    next (next x) = 2147483647 := by
  unfold Logic.Fits at ok
  have eq : x = 2147483646 ∨ x = 2147483647 := by omega
  rcases eq with rfl | rfl <;> rfl

theorem reject_overflow : ¬ post 2147483646 [] (2147483646 + 2) := by
  unfold post
  decide

end Theseus.Library.Concurrent.Cell
