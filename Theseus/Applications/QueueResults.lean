import Theseus.Applications.QueueLink
import Theseus.Applications.QueueParallel
import Theseus.Library.Queue.Witness
import Theseus.Library.Concurrent.FifoWitness

namespace Theseus.Applications.Bounded
open Library Library.Concurrent Library.Concurrent.FIFO

theorem exactA (o : Outcome) : OutcomeOf Queue.clientA o ↔ o = .normal 0 :=
  ⟨verifiedA.only,fun h => h.symm ▸ Queue.witnessA⟩

theorem exactB (o : Outcome) : OutcomeOf Queue.clientB o ↔ o = .normal 20 :=
  ⟨verifiedB.only,fun h => h.symm ▸ Queue.witnessB⟩

theorem exactParallel (o : Outcome) :
    (∃ h es, Path program parallel (.boot (initial program)) (.finish h es (.final o))) ↔
      o = .normal 0 ∨ o = .normal 1 := by
  constructor
  · rintro ⟨_,_,path⟩
    exact only path
  · rintro (rfl|rfl)
    · exact ⟨_,FIFO.Witness.zero⟩
    · exact ⟨_,FIFO.Witness.one⟩

end Theseus.Applications.Bounded
