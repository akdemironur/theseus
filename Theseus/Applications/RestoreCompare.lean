import Theseus.Applications.RestoreTrace
import Theseus.Logic.RestoreMain

/-! Type bridge only. The original pure post is in the earlier caller
setup module. Neither open proof nor either link imports that module. -/
namespace Theseus.Applications.Restoration
open Logic Iris Iris.BI
local bi (IProp CppGF)

theorem original (api : Guard.AttemptSpec) (φ : Word → Outcome → Prop)
    (onThrow : φ [Guard.event] (.normal 79)) (onReturn : φ [Guard.event] (.normal 83))
    (γ : GName) :
    initialWorld γ (initial restore) ⊢
      wp restore (initial restore) [] (RestoreClient.purePost φ) :=
  verify api φ onThrow onReturn γ

end Theseus.Applications.Restoration
