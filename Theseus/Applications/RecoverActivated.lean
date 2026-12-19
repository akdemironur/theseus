import Theseus.Applications.RecoverContracts
import Theseus.Framework.ActivationMode

namespace Theseus.Applications.Restoration.Header
open Logic Logic.Guard Framework Iris Iris.BI
local bi (IProp CppGF)

theorem atExit {γ : GName} {src} {c : Caller} {n a b v : Int} {u : Bool} :
    guardOwn γ src n ⊢ guardOwn γ (owed c n a b v u) n := by
  unfold guardOwn
  iintro ⟨-,G⟩
  iframe
  ipureintro
  exact (dtor_ready ..).1

attribute [local cpp_resource] atExit

theorem operation (body : Stmt) (ctor : Build body) (destroy : Release body)
    (bump : BumpSpec (unit body)) : AttemptAt (unit body) := by
  intro γ i order args k vs c n a b gathered safe fits room _ _
  cpp_scope gathered [ctor γ c n a b, bump.applyAt fits room,
    destroy γ c n a b (n+1) true, destroy γ c n a b (n+1) false]

end Theseus.Applications.Restoration.Header
