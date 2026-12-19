import Theseus.Applications.CellProgram
import Theseus.Applications.CellContract

namespace Theseus.Applications.Protected.Native
open Framework Library.Concurrent.Cell

theorem caller (spec : Operation program "bump" effect) : client.Correct effect (· = 2) := by
  cpp_client

end Theseus.Applications.Protected.Native
