import ActiveCutControls
import Theseus.Logic.Start

/-! The active receiver has its own live activation. Retain the caller
    scopes below it and protect the exception object until propagation. -/
namespace Composition.ActiveCut
open Theseus Logic Framework Framework.Failure Framework.LifetimeComposition
open RollbackTrace Library.Recovery Iris Iris.BI
open scoped CoreLife.Validator
local bi (IProp CppGF)

def payload : Addr := ⟨8,0⟩
def saved := running.blocks[payload.block]?.join.get (by lifetime_eq)
def updated := released.blocks[cell.block]?.join.get (by lifetime_eq)
def returning : Port := ⟨q.k,q.vs,.raised q.ex,released⟩
def caller : Outside := ⟨fun j => j = payload.block,released.scopes⟩

theorem liveBefore : HasInt running cell slot 5 ∧ HasInt running payload saved 7 ∧
    cell.block ≠ payload.block ∧ q.ex = ⟨.int,.loc payload⟩ := by
  refine ⟨?_,?_,by decide,?_⟩
  · cpp_live_int
  · cpp_live_int
  · lifetime_eq

theorem liveAfter : HasInt released cell updated 31 ∧
    updated.generation = slot.generation ∧ HasInt released payload saved 7 ∧
    released.blocks[payload.block]? = effect.blocks[payload.block]? := by
  refine ⟨?_,?_,?_,?_⟩
  · cpp_live_int
  · lifetime_eq
  · cpp_live_int
  · lifetime_eq

theorem stack : released.scopes <:+ running.scopes := by
  refine ⟨running.scopes.take 1,?_⟩
  lifetime_eq

/-- The cut after the write still has the active receiver scope. -/
theorem borrow (γ : GName) (F : Assertion) :
    Fragment γ body caller inside assigned iprop(point γ cell slot.generation 5 ∗ F)
      iprop(point γ cell slot.generation 8 ∗ F) [] := by
  have h := writeFrame γ F
  refine ⟨h.path,⟨stack,?_,?_⟩,h.act⟩
  · exact List.IsSuffix.trans stack h.keep.after
  · intro j eq
    exact h.keep.slots j (eq.symm ▸ liveBefore.2.2.1)

theorem preserves : Preserves effect released cell := by
  apply Keeps.all liveAfter.1.runtime
  rw [show effect.blocks.size = 10 by lifetime_eq]
  repeat
    apply Keeps.step
    focus first
      | exact .inl (by decide)
      | right; left; lifetime_eq
      | right; right; lifetime_eq
  exact Keeps.empty

/-- Only Outer is entered after the live cut. The raised exit resumes
    the saved stack after the member generations and parent are gone. -/
theorem discharge (γ : GName) (F : Assertion) :
    Fragment γ body caller assigned returning iprop(point γ cell slot.generation 8 ∗ F)
      iprop(point γ cell slot.generation 31 ∗ F) [.entered outer] := by
  apply Fragment.frame
  apply Fragment.lift suffix
  · refine ⟨List.IsSuffix.trans stack (writeFrame γ F).keep.after,List.suffix_rfl,?_⟩
    intro j eq
    change j = payload.block at eq
    subst j
    exact liveAfter.2.2.2
  · have h := change_point (γ := γ) (n := 8) (g := slot.generation) liveAfter.1 preserves
    rw [liveAfter.2.1] at h
    exact h

theorem compose (γ : GName) (F : Assertion) :
    Fragment γ body caller inside returning iprop(point γ cell slot.generation 5 ∗ F)
      iprop(point γ cell slot.generation 31 ∗ F) [.entered outer] :=
  (borrow γ F).bind (discharge γ F)

end Composition.ActiveCut
