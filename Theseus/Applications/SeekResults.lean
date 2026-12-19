import Theseus.Applications.SeekLink
import Theseus.Applications.SeekWitness

namespace Theseus.Applications.SeekClient
open Library.Search Logic

theorem exactPointer (o : Outcome) : OutcomeOf pointer o ↔ o = .normal 1 :=
  ⟨verifiedPointer.only,fun h => h.symm ▸ witnessPointer⟩

theorem exactCursor (o : Outcome) : OutcomeOf cursor o ↔ o = .normal 2 :=
  ⟨verifiedCursor.only,fun h => h.symm ▸ witnessCursor⟩

theorem exactGuarded (o : Outcome) : OutcomeOf guardedProgram o ↔ o = .normal 0 :=
  ⟨verifiedGuarded.only,fun h => h.symm ▸ witnessGuarded⟩

theorem reject_late : ¬ VerifiedMain pointer (· = 2) (fun _ => False) := by
  intro bad
  exact (by decide : (1 : Int) ≠ 2) (Outcome.normal.inj (bad.only witnessPointer))

theorem reject_outside : ¬ VerifiedMain cursor (· = 0) (fun _ => False) := by
  intro bad
  exact (by decide : (2 : Int) ≠ 0) (Outcome.normal.inj (bad.only witnessCursor))

theorem reject_early : ¬ VerifiedMain guardedProgram (· = 31) (fun _ => False) := by
  intro bad
  exact (by decide : (0 : Int) ≠ 31) (Outcome.normal.inj (bad.only witnessGuarded))

end Theseus.Applications.SeekClient
