import Theseus.Framework
import Theseus.Framework.VCMode

namespace App
open Theseus Theseus.Logic

def remaining (n : Int) : Int := if n < 4 then 0 else n - 4

def Spec (p : Program) : Prop :=
  ∀ n : Int, Fits n →
    cpp_ref p "redeem" [n ↦ remaining n] returns remaining n

end App
