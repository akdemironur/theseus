import Theseus.Library.Integral.Increment
import Theseus.Framework.IntegralMode
import Theseus.Framework.Reference

namespace Theseus.Applications.Integral
open Logic Framework Library.Integral

theorem advance {p : Program} (link : Header.Linked increment p) {x : Int} (valid : Fits x) :
    Write p "next_code" x
      (if x = 2147483647 then -2147483648 else x+1)
      (if x = 2147483647 then -2147483648 else x+1) := by
  cpp_verify using link

end Theseus.Applications.Integral
