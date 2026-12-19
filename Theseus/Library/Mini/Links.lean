import Theseus.Header
import Theseus.Library.Mini.Library
import Theseus.Library.Mini.Program

namespace Theseus.Library.Mini

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

end Theseus.Library.Mini
