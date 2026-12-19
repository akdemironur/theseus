import Theseus.Applications.CellClient
import Theseus.Applications.CellImplementation

namespace Theseus.Applications.Protected.Native
open Library.Concurrent.Cell

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : client.Correct effect (· = 2) := caller (implementation linked)

end Theseus.Applications.Protected.Native
