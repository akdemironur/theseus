import Theseus.Logic

/-! The interface shared by the header proof and all callers. -/
namespace Theseus.Library.Tutorial
open Logic

def Spec (p : Program) : Prop :=
  ∀ n : Int, Fits n → Fits ((n + 3) * 2) →
    cpp_ref p "award" [n ↦ n + 3] returns (n + 3) * 2

end Theseus.Library.Tutorial
