import Theseus.Library.Search.Link
import Theseus.Library.Search.Witness

/-! Reachability and independent postcondition controls for the two
clients. A later duplicate must not substitute for the first match.
An element outside the interval must not turn a miss into a hit. -/
namespace Theseus.Library.Search

theorem exactPointer (o : Outcome) : OutcomeOf pointer o ↔ o = .normal 1 :=
  ⟨verifiedPointer.only,fun h => h.symm ▸ witnessPointer⟩

theorem exactCursor (o : Outcome) : OutcomeOf cursor o ↔ o = .normal 2 :=
  ⟨verifiedCursor.only,fun h => h.symm ▸ witnessCursor⟩

theorem reject_late : ¬ Logic.VerifiedMain pointer (· = 2) (fun _ => False) := by
  intro bad
  exact (by decide : (1 : Int) ≠ 2) (Outcome.normal.inj (bad.only witnessPointer))

theorem reject_outside : ¬ Logic.VerifiedMain cursor (· = 0) (fun _ => False) := by
  intro bad
  exact (by decide : (2 : Int) ≠ 0) (Outcome.normal.inj (bad.only witnessCursor))

end Theseus.Library.Search
