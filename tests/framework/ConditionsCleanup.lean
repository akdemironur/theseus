import Theseus.Framework.VCMode
import Theseus.Applications.RestoreContracts

namespace Erase
open Theseus Logic Logic.Guard Framework Iris Iris.BI Applications.Restoration
local bi (IProp CppGF)

theorem obligation {γ : GName} {src} {c : Caller} {n a b v : Int} {u : Bool} :
    guardOwn γ src n ⊢ guardOwn γ (owed c n a b v u) n := by
  unfold guardOwn
  iintro ⟨-,G⟩
  iframe
  ipureintro
  exact (dtor_ready ..).1

attribute [local cpp_resource] obligation

set_option theseus.traceVC true in
theorem bothExits (ctor : ConstructorSpec) (destroy : DestructorSpec) (bump : BumpSpec restore) :
    AttemptSpec := by
  intro γ i order args k vs c n a b gathered safe fits room _ _
  cpp_scope_enter gathered
  cpp_vc_run [ctor γ c n a b, bump.applyAt fits room,
    destroy γ c n a b (n+1) true, destroy γ c n a b (n+1) false]

end Erase
