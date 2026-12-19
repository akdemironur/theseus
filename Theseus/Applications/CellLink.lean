import Theseus.Applications.CellCompat
import Theseus.Applications.CellImplementation
import Theseus.Library.Concurrent.CellEntry

namespace Theseus.Applications.Protected
open Library.Concurrent Cell

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : Verified program config (model 0) resources (post 0) :=
  verify entry (by unfold Logic.Fits; decide) (implementation linked)

end Theseus.Applications.Protected
