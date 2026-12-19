import Theseus.Applications.AdvanceCode
import Theseus.Applications.AdjustCode
import Theseus.Library.Integral.IncrementProgram
import Theseus.Library.Integral.AdjustmentProgram

namespace Theseus.Applications.Integral
open Logic Framework Library.Integral

theorem referenceLink : Header.Linked increment incrementProgram := by
  constructor <;> first | rfl | decide

theorem methodLink : Header.Linked adjustment adjustmentProgram := by
  constructor <;> first | rfl | decide

theorem referenceSpec {x : Int} (valid : Fits x) :
    RefSpec incrementProgram "next_code" x
      (if x = 2147483647 then -2147483648 else x+1)
      (if x = 2147483647 then -2147483648 else x+1) :=
  fun γ i k vs m a g _ => (advance referenceLink valid).spec γ i k vs m a g

theorem methodSpec (c : Projection) (a : Addr) (g : Nat) {x n : Int} (fits : Fits (n-x)) :
    Output (operation.link methodLink) (amount.link methodLink) c a g x n (n-x)
      (if n-x = -1 then 0 else 1) :=
  adjust methodLink c a g fits

end Theseus.Applications.Integral
