import Theseus.Library.Dynamic.RollbackLink
import Theseus.Library.Dynamic.RollbackWitness

namespace Theseus.Library.Dynamic.Rollback

theorem exact_result (o : Outcome) : OutcomeOf rollbackProgram o ↔ o = .normal 17 :=
  ⟨only, fun h => h.symm ▸ witness⟩

theorem wrong_result {z : Int} (ne : z ≠ 17) :
    ¬ Logic.VerifiedMain rollbackProgram (· = z) (fun _ => False) := by
  intro bad
  exact ne (Outcome.normal.inj (bad.only witness)).symm

end Theseus.Library.Dynamic.Rollback
