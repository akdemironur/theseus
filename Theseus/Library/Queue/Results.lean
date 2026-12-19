import Theseus.Library.Queue.Link
import Theseus.Library.Queue.Witness

namespace Theseus.Library.Queue

theorem exactA (o : Outcome) : OutcomeOf clientA o ↔ o = .normal 0 :=
  ⟨onlyA, fun h => h.symm ▸ witnessA⟩

theorem exactB (o : Outcome) : OutcomeOf clientB o ↔ o = .normal 20 :=
  ⟨onlyB, fun h => h.symm ▸ witnessB⟩

theorem wrongB : ¬ Logic.VerifiedMain clientB (· = 30) (fun _ => False) := by
  intro bad
  exact (by decide : (20 : Int) ≠ 30) (Outcome.normal.inj (bad.only witnessB))

end Theseus.Library.Queue
