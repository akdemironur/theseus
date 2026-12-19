import Theseus.Framework.ActivationMode
import Theseus.Applications.RestoreContracts

/-! The caller of these three opaque contracts only needs a spatial
law for its model and the contract instances to make available. -/
namespace Theseus.Applications.Restoration
open Logic Logic.Guard Framework Iris Iris.BI
local bi (IProp CppGF)

/-- Retain the same saved value and generation while re-establishing
the model invariant at the physical destructor precondition. -/
theorem restoreGuard {γ : GName} {src} {c : Caller} {n a b v : Int} {u : Bool} :
    guardOwn γ src n ⊢ guardOwn γ (owed c n a b v u) n := by
  unfold guardOwn
  iintro ⟨-,G⟩
  iframe
  ipureintro
  exact (dtor_ready ..).1

attribute [local cpp_resource] restoreGuard

theorem openActivated (ctor : ConstructorSpec) (destroy : DestructorSpec) (bump : BumpSpec restore) :
    AttemptSpec := by
  intro γ i order args k vs c n a b gathered safe fits room _ _
  cpp_scope gathered [ctor γ c n a b, bump.applyAt fits room,
    destroy γ c n a b (n+1) true, destroy γ c n a b (n+1) false]

end Theseus.Applications.Restoration
