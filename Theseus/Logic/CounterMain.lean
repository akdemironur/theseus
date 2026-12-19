import Theseus.Logic
import Theseus.Logic.CounterMainRules

/-! Source-level client, elaborated independently of the bodies. -/
namespace Theseus.Logic.Counter
open Main Iris Iris.BI
local bi (IProp CppGF)

theorem main_client (make : CtorSpec) (step : ∀ c : Site, AdvanceSpec counter c.view)
    (get : ∀ c : Site, ReadSpec counter c.view) :
    VerifiedMain counter (· = 42) (fun _ => False) := by
  intro γ
  cpp_apply begin_main
  cpp_apply construct_c make 38 rfl (by cpp_range)
  cpp_apply construct_other make 2 rfl (by cpp_range)
  cpp_apply reserve_y
  cpp_object_call (step _ 38 (by cpp_range) (by cpp_range))
    with (CounterRep γ (other 38) 2)
  cpp_apply finish_y
  cpp_apply both_orders (get _ 2 (by cpp_range)) (by cpp_range)
  cpp_apply close_scope
  unfold results
  ipureintro
  rfl

end Theseus.Logic.Counter
