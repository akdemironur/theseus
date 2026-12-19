import Theseus.Header
import Theseus.Library.Ring.Library
import Theseus.Library.Ring.Window
import Theseus.Library.Ring.Weighted

/-! Each independently elaborated caller links the very same complete
selected library. The checks compare definitions, including bodies. -/

namespace Theseus.Library.Ring

theorem linkWindow : Header.Linked library window := by
  constructor <;> first | rfl | decide

theorem linkWeighted : Header.Linked library weighted := by
  constructor <;> first | rfl | decide

end Theseus.Library.Ring
