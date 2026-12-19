import Theseus.Logic.GuardSpec

noncomputable section
namespace Theseus.Applications.Restoration
open Logic Logic.Guard Iris Iris.BI
local bi (IProp CppGF)

/-- The original open contract with the translation unit abstracted. -/
def AttemptAt (p : Program) : Prop :=
  ∀ γ i order args k vs (c : Caller) n a b,
    gather order args = ([.loc x,.num a,.num b],vs) →
    escapesCleanup ex k = false → Fits n → n < 2147483647 → Fits a → Fits b →
    Call γ p i fn order args (c.mem n) (point γ x c.generation n) k vs
      (attemptPost γ c n a b)

end Theseus.Applications.Restoration
