import Theseus.Header
import Theseus.Library.Unique.Library
import Theseus.Library.Unique.ProgramA
import Theseus.Library.Unique.ProgramB

namespace Theseus.Library.Unique

theorem linkA : Header.Linked library programA := by
  constructor <;> first | rfl | decide

theorem linkB : Header.Linked library programB := by
  constructor <;> first | rfl | decide

end Theseus.Library.Unique
