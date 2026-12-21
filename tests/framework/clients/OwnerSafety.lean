import OwnerComplete
import Theseus.Logic.Normal

/-! Universal observations follow from the continuation proofs. No
    separate run is assumed. The history conclusion ranges over every
    terminating all-choice walk. -/
noncomputable section
namespace Owner
open Theseus Theseus.Logic Theseus.RollbackTrace Iris Iris.BI
open Client Install Provider
local bi (IProp CppGF)

theorem Client.Complete.observes {p : Program} {value : Int} {size : Nat}
    {expected w : Word} {o : Outcome}
    (proof : Client.Complete p value size expected)
    (walk : Walk p .all (initial p) w (.final o)) : w = expected ∧ o = .normal value := by
  let result : Logic.Post := fun w o => iprop(⌜w = expected ∧ o = .normal value⌝)
  have checked : ∀ γ, iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] result) := by
    intro γ
    apply proof
    intro out sc _ _
    have empty : out.actions = [] := by simp [Memory.actions,sc,Memory.interleaveExits]
    apply (Arguments.mainReturn empty).wp
    apply wp_end
    iintro _
    unfold result
    ipureintro
    exact ⟨rfl,rfl⟩
  exact closed_post checked walk .rfl

theorem transferSafe : NormalResult Pair.clientTransferB 12 := transferVerified.normal
theorem recoverSafe : NormalResult Pair.clientRecoverB 18 := recoverVerified.normal

theorem transferTrace {w : Word} {o : Outcome}
    (path : Walk Pair.clientTransferB .all (initial Pair.clientTransferB) w (.final o)) :
    w = disposed names src dst ∧ o = .normal 12 :=
  transferred.observes path

theorem recoverTrace {w : Word} {o : Outcome}
    (path : Walk Pair.clientRecoverB .all (initial Pair.clientRecoverB) w (.final o)) :
    w = Recovery.event names both ++ disposed names src occupied ∧ o = .normal 18 :=
  recovered.observes path

#print axioms transferSafe
#print axioms recoverSafe
#print axioms transferTrace
#print axioms recoverTrace

end Owner
