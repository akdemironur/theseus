import Theseus.Applications.CellContract
import Theseus.Library.Concurrent.CellLibrary

namespace Theseus.Applications.Protected
open Framework Library.Concurrent.Cell

theorem implementation {p : Program} (link : Header.Linked library p) :
    Operation p "bump" effect := by
  cpp_verify using link

end Theseus.Applications.Protected
