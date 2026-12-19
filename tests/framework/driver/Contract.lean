import Theseus.Framework
import Theseus.Framework.VCMode

namespace App
open Theseus Theseus.Logic

def Spec (p : Program) : Prop :=
  ∀ n : Int, Fits n → Fits ((n + 3) * 2) →
    cpp_ref p "award" [n ↦ n + 3] returns (n + 3) * 2

end App
