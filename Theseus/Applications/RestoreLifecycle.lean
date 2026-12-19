import Theseus.Applications.RestoreContracts
import Theseus.Framework.Construct
import Theseus.Framework.ScalarFrame
import Theseus.Applications.RestoreCleanup

namespace Theseus.Applications.Restoration
open Logic Logic.Guard Framework Iris Iris.BI
local bi (IProp CppGF)

theorem buildGuard (c : Caller) (n a b : Int) :
    Exec restore statements[0]! (entering c n a b).enter (constructed c n a b) := by
  cpp_construct

theorem constructor_body : Constructor :=
  fun c n a b k vs => ⟨buildGuard c n a b k vs, ctor_owns ..⟩

theorem destructor_body : Destructor :=
  fun c n a b v u k vs _ => ⟨guardDispose c n a b v u k vs,(restored ..).1⟩

theorem constructor_spec (body : Constructor) : ConstructorSpec := by
  intro γ c n a b k vs
  obtain ⟨path,live⟩ := body c n a b k vs
  refine Action.lift path ?_
  have frame : Preserves (entering c n a b).enter (constructed c n a b) saved := by
    cpp_preserve
  have issue := fresh_point (γ := γ) live.stored rfl frame
  rw [show addr localLayout.copy = saved from rfl,
      show (localLayout.member n).generation = localLayout.copyGeneration from rfl] at issue
  unfold guardOwn
  iintro ⟨W,X⟩
  imod issue $$ W with ⟨W,S⟩
  imodintro
  iframe
  ipureintro
  exact live

theorem destructor_spec (body : Destructor) : DestructorSpec := by
  intro γ c n a b v u k vs
  have token := (dtor_ready c n a b v u).1
  refine Action.lift (body c n a b v u k vs token).1 ?_
  have ref : HasInt (owed c n a b v u) x (c.cell v) v := by
    cases u <;> exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have frame : Preserves (putInt (owed c n a b v u) x (c.cell v) n)
      (destroyed c n a b v u) saved := by
    cases u <;> cpp_preserve
  have retire := end_point (γ := γ) (g := localLayout.copyGeneration) (n := n)
    (restored c n a b v u).2.2 frame
  have restoreRef := write_point (γ := γ) ref n
  rw [show (c.cell v).generation = c.generation from rfl] at restoreRef
  unfold guardOwn
  iintro ⟨W,X,-,S⟩
  imod restoreRef $$ [$W $X] with ⟨W,X⟩
  imod retire $$ [$W $S] with W
  imodintro
  iframe

end Theseus.Applications.Restoration
