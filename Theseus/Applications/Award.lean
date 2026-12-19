import Theseus.Framework
import Theseus.Library.Tutorial.Library

namespace Theseus.Applications
open Logic Library.Tutorial

theorem award {p : Program} (link : Header.Linked library p) (n : Int)
    (input : Fits n) (doubled : Fits ((n + 3) * 2)) :
    cpp_ref p "award" [n ↦ n + 3] returns (n + 3) * 2 := by
  cpp_verify using link

end Theseus.Applications
