import RegistrationBase

/-! One opt-in import changes both discovery paths for these two getters. -/
namespace History.Registration

attribute [cpp_vc_rule] Observers.loadA History.movedRead

instance (priority := high) installedA : Solver ReadA := ⟨by unfold ReadA; cpp_apply_vc⟩
instance (priority := high) installedB : Solver ReadB := ⟨by unfold ReadB; cpp_apply_vc⟩

end History.Registration
