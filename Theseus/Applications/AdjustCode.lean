import Theseus.Library.Integral.Adjustment
import Theseus.Framework.IntegralMode
import Theseus.Framework.Method

namespace Theseus.Applications.Integral
open Logic Framework Library.Integral

def operation := cpp_select% (select adjustment_declarations (.method "Offset" "adjust"))
def amount := cpp_select% (field adjustment_declarations "Offset" "difference")

theorem adjust {p : Program} (link : Header.Linked adjustment p)
    (c : Projection) (a : Addr) (g : Nat) {x n : Int} (fits : Fits (n-x)) :
    Output (operation.link link) (amount.link link) c a g x n (n-x)
      (if n-x = -1 then 0 else 1) := by
  cpp_verify

end Theseus.Applications.Integral
