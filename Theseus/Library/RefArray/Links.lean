import Theseus.Header
import Theseus.Library.RefArray.Library
import Theseus.Library.RefArray.Numbers
import Theseus.Library.RefArray.Objects
import Theseus.Library.Mini.Library

/-! The instantiated declarations precede each caller. The Tracked
implementation in this import also includes the complete, unchanged
MiniVector library, so its contracts can be applied directly. -/
namespace Theseus.Library.RefArray

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem linkNumbers : Header.Linked library numbers := by
  constructor <;> first | rfl | decide

theorem linkObjects : Header.Linked library objects := by
  constructor <;> first | rfl | decide

theorem trackedObjects : Header.Linked Mini.library objects := by
  constructor <;> first | rfl | decide

end Theseus.Library.RefArray
