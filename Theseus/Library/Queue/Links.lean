import Theseus.Header
import Theseus.Library.Queue.Library
import Theseus.Library.Queue.A
import Theseus.Library.Queue.B

/-! Compare complete imported programs in the kernel. No execution
or client proof is needed to check these instances. -/

namespace Theseus.Library.Queue

theorem linkA : Header.Linked library clientA := by
  constructor <;> first | rfl | decide

theorem linkB : Header.Linked library clientB := by
  constructor <;> first | rfl | decide

end Theseus.Library.Queue
