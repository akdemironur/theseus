import OwnerSafety
import OwnerWitness

/-! Join the independent reachability witnesses only after checking
    the universal outcomes, deallocation obligations and event order. -/
namespace Owner
open Theseus Theseus.Logic Theseus.RollbackTrace
open Client Install Provider

theorem transfer_exact (o : Outcome) : OutcomeOf Pair.clientTransferB o ↔ o = .normal 12 :=
  ⟨transferVerified.only,fun eq => eq.symm ▸ Reachable.transfer⟩

theorem recover_exact (o : Outcome) : OutcomeOf Pair.clientRecoverB o ↔ o = .normal 18 :=
  ⟨recoverVerified.only,fun eq => eq.symm ▸ Reachable.recover⟩

theorem transfer_walk (w : Word) (o : Outcome) :
    Walk Pair.clientTransferB .all (initial Pair.clientTransferB) w (.final o) ↔
    w = disposed names src dst ∧ o = .normal 12 := by
  refine ⟨transferTrace,?_⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨_,run,final⟩ := Reachable.transfer
  cases final
  obtain ⟨events,path⟩ := observed run
  exact (transferTrace path).1 ▸ path

theorem recover_walk (w : Word) (o : Outcome) :
    Walk Pair.clientRecoverB .all (initial Pair.clientRecoverB) w (.final o) ↔
    w = Recovery.event names both ++ disposed names src occupied ∧ o = .normal 18 := by
  refine ⟨recoverTrace,?_⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨_,run,final⟩ := Reachable.recover
  cases final
  obtain ⟨events,path⟩ := observed run
  exact (recoverTrace path).1 ▸ path

theorem rejectForgottenRelease :
    ¬ Walk Pair.clientRecoverB .all (initial Pair.clientRecoverB)
      (disposed names src occupied) (.final (.normal 18)) := by
  intro path
  have lengths : 2 = 3 := congrArg List.length (recoverTrace path).1
  contradiction

theorem rejectUnreplaced :
    ¬ VerifiedMain Pair.clientRecoverB (· = 15) (fun _ => False) :=
  fun bad => (by decide : (18 : Int) ≠ 15) (Outcome.normal.inj (bad.only Reachable.recover))

#print axioms transfer_exact
#print axioms recover_exact
#print axioms transfer_walk
#print axioms recover_walk
#print axioms rejectForgottenRelease
#print axioms rejectUnreplaced

end Owner
