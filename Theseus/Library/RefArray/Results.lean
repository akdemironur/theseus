import Theseus.Library.RefArray.NumberLink
import Theseus.Library.RefArray.ObjectLink
import Theseus.Library.RefArray.Witness

/-! Reachability witnesses are separate from both generic proofs.
Each open proof excludes retaining the original first value. -/
namespace Theseus.Library.RefArray

theorem exactNumbers (o : Outcome) : OutcomeOf numbers o ↔ o = .normal 42 :=
  ⟨verifiedNumbers.only,fun h => h.symm ▸ witnessNumbers⟩

theorem exactObjects (o : Outcome) : OutcomeOf objects o ↔ o = .normal 20 :=
  ⟨verifiedObjects.only,fun h => h.symm ▸ witnessObjects⟩

theorem reject_unchanged_numbers : ¬ Logic.VerifiedMain numbers (· = 7) (fun _ => False) := by
  intro bad
  exact (by decide : (42 : Int) ≠ 7) (Outcome.normal.inj (bad.only witnessNumbers))

theorem reject_unchanged_objects : ¬ Logic.VerifiedMain objects (· = 7) (fun _ => False) := by
  intro bad
  exact (by decide : (20 : Int) ≠ 7) (Outcome.normal.inj (bad.only witnessObjects))

end Theseus.Library.RefArray
