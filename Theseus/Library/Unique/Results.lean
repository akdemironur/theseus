import Theseus.Library.Unique.Link
import Theseus.Library.Unique.Witness

namespace Theseus.Library.Unique

theorem exactA (o : Outcome) : OutcomeOf programA o ↔ o = .normal 42 :=
  ⟨onlyA,fun h => h.symm ▸ witnessA⟩

theorem reject_owning_source : ¬ Logic.VerifiedMain programA (· = 1) (fun _ => False) := by
  intro bad
  exact (by decide : (42 : Int) ≠ 1) (Outcome.normal.inj (bad.only witnessA))

end Theseus.Library.Unique
