import Theseus.Header
import Theseus.Library.Search.Library
import Theseus.Library.Search.Pointer
import Theseus.Library.Search.Cursor

/-! The independently compiled clients have exactly the same selected
function bodies, method identities and record declarations. -/
namespace Theseus.Library.Search

theorem linkPointer : Header.Linked library pointer := by
  constructor <;> first | rfl | decide

theorem linkCursor : Header.Linked library cursor := by
  constructor <;> first | rfl | decide

end Theseus.Library.Search
